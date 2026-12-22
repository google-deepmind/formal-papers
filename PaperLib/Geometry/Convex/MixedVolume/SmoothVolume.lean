module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.MixedVolume.GrassmannRadon
public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant
public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
public import PaperLib.Geometry.Convex.SupportFunction

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Mixed Volumes and Translation-Free Radial Volume Integral

This module defines the **mixed volume** `ConvexBody.mixedVolume` of an $n$-tuple of nonempty
compact convex bodies on `EuclideanSpace ℝ (Fin n)` via polarization of $n$-dimensional Lebesgue
volume, establishes Hausdorff-metric continuity of volume and mixed volume, and proves
support-function, smoothness, tangential-Hessian, and volume properties of
`ConvexBody.closedUnitBall` together with the translation-free radial volume integral formula on
`IsC2Plus` convex bodies and the continuity of tangential Hessian mixed discriminants on the unit
sphere.

## Main declarations

- `ConvexBody.mixedVolume`: mixed volume $V(K_1, \dots, K_n)$ defined by polarization of
  $n$-dimensional Lebesgue volume.
- `ConvexBody.continuous_volume_real`, `ConvexBody.continuous_mixedVolume`: Hausdorff-metric
  continuity of `volume.real` and joint Hausdorff-metric continuity of `mixedVolume`.
- `ConvexBody.IsC2Plus.volume_real_eq_integral`: translation-free $n$-dimensional radial volume
  integral formula on `IsC2Plus` convex bodies (without requiring `0 ∈ interior K`).
- `ConvexBody.mixedVolume_closedUnitBall_fin_two`: concrete planar witness evaluating the mixed
  volume of `(closedUnitBall (EuclideanSpace ℝ (Fin 2)), closedUnitBall (EuclideanSpace ℝ (Fin 2)))`
  to `Real.pi`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

section ClosedUnitBall

@[simp, grind =]
theorem mem_closedUnitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {x : E} :
    x ∈ closedUnitBall E ↔ ‖x‖ ≤ 1 := by
  rw [← SetLike.mem_coe, coe_closedUnitBall, mem_closedBall_zero_iff]

@[simp, grind =]
theorem innerSupportFun_closedUnitBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    (closedUnitBall E).innerSupportFun x = ‖x‖ := by
  rw [SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm),
    innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
  simp [InnerProductSpace.toDual_apply_apply]

/-- The closed Euclidean unit ball `closedUnitBall (EuclideanSpace ℝ (Fin n))` is `C²_+` in every
dimension `n`. -/
theorem isC2Plus_closedUnitBall (n : ℕ) :
    (closedUnitBall (EuclideanSpace ℝ (Fin n))).IsC2Plus := by
  rw [SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)]
  exact IsC2Plus.closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one

/-- The interior of `closedUnitBall E` is nonempty. -/
theorem interior_closedUnitBall_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] :
    (interior (closedUnitBall E : Set E)).Nonempty :=
  ⟨0, zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall⟩

/-- The $n$-dimensional real volume of `closedUnitBall (EuclideanSpace ℝ (Fin n))` equals
`unitBallVol n`. -/
theorem volume_real_closedUnitBall_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (closedUnitBall (EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n))) =
      unitBallVol n := by
  rw [coe_closedUnitBall, unitBallVol_eq_closedBall]

/-- At every unit direction `u`, the tangential Hessian of
`(closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun` is the identity endomorphism on
`(ℝ ∙ u)ᗮ`. -/
@[simp]
theorem tangentialHessian_closedUnitBall {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tangentialHessian (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun
        (u : EuclideanSpace ℝ (Fin n)) =
      LinearMap.id := by
  rw [show (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun = fun x ↦ ‖x‖ from
    funext innerSupportFun_closedUnitBall]
  exact tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere u)

end ClosedUnitBall

/-! ### Polarization definition of mixed volume and Hausdorff continuity -/

section MixedVolumeDef

/-- The mixed volume $V(K_1, \dots, K_n)$ of an $n$-tuple of convex bodies in
`EuclideanSpace ℝ (Fin n)`, defined by polarization of $n$-dimensional Lebesgue volume:
$$V(K_1, \dots, K_n) = \frac{1}{n!} \sum_{I \subseteq \{1, \dots, n\}} (-1)^{n - |I|}
  \mathrm{vol}_n\left(\sum_{i \in I} K_i\right).$$ -/
def mixedVolume {n : ℕ} (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑ I : Finset (Fin n),
      (-1 : ℝ) ^ (n - I.card) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `ConvexBody.mixedVolume`. -/
theorem mixedVolume_def {n : ℕ} (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume K =
      (1 / (n.factorial : ℝ)) *
        ∑ I : Finset (Fin n),
          (-1 : ℝ) ^ (n - I.card) *
            (volume : Measure (EuclideanSpace ℝ (Fin n))).real
              ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) :
                Set (EuclideanSpace ℝ (Fin n))) := (rfl)

/-- In dimension `0`, the mixed volume of the unique empty tuple equals `1`. -/
@[simp, grind =]
theorem mixedVolume_fin_zero (K : Fin 0 → ConvexBody (EuclideanSpace ℝ (Fin 0))) :
    mixedVolume K = 1 := by
  rw [mixedVolume_def, Finset.univ_unique, Finset.sum_singleton,
    show (default : Finset (Fin 0)) = ∅ from Finset.eq_empty_of_isEmpty _]
  have hsub : ((0 : ConvexBody (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
    ext x; simp [Subsingleton.elim x 0]
  simp only [Finset.card_empty, Nat.sub_zero, pow_zero, one_mul, Finset.sum_empty,
    Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero]
  rw [hsub, ← unitBallVol_def, unitBallVol_zero]

/-- Minkowski addition is jointly continuous with respect to the Hausdorff metric on
`ConvexBody V`. -/
@[continuity, fun_prop]
theorem continuous_add_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous fun p : ConvexBody V × ConvexBody V ↦ p.1 + p.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨K₁, K₂⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨L₁, L₂⟩ hL ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hL
  linarith [ConvexBody.dist_add_add_le L₁ L₂ K₁ K₂]

/-- Finite Minkowski sums of continuous families of convex bodies are Hausdorff-continuous. -/
theorem continuous_finset_sum {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ConvexBody V} (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact continuous_add_pair.comp
      ((hf a (Finset.mem_insert_self a s)).prodMk
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Scalar dilation `K ↦ c • K` is Hausdorff-continuous on `ConvexBody V`. -/
@[continuity, fun_prop]
theorem continuous_const_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : ℝ) :
    Continuous fun K : ConvexBody V ↦ c • K := by
  let T : V →L[ℝ] V := c • ContinuousLinearMap.id ℝ V
  have hfn : (fun K : ConvexBody V ↦ c • K) = fun K ↦ K.map T := funext fun K ↦ by
    ext x
    simp [T, coe_smul, Set.mem_smul_set]
  rw [hfn]
  rw [Metric.continuous_iff]; intro K ε hε
  refine ⟨ε / (‖T‖ + 1), div_pos hε (by positivity), fun L hLK ↦ ?_⟩
  have hstep : ∀ (A B : ConvexBody V), dist A B < ε / (‖T‖ + 1) →
      ∀ y ∈ (A.map T : Set V), ∃ z ∈ (B.map T : Set V), dist y z ≤ ‖T‖ * (ε / (‖T‖ + 1)) := by
    intro A B hAB y hy; rw [coe_map] at hy; rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hxw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hAB
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded)
    refine ⟨T w, by rw [coe_map]; exact ⟨w, hw, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (T.le_opNorm (x - w)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxw.le) (norm_nonneg T))
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (hstep L K hLK) (hstep K L (by rwa [dist_comm]))) ?_
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith

/-- Lebesgue real volume `K ↦ volume.real (K : Set V)` is continuous with respect to the
Hausdorff metric on `ConvexBody V`. -/
@[continuity, fun_prop]
theorem continuous_volume_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    Continuous fun K : ConvexBody V ↦ (volume : Measure V).real (K : Set V) := by
  rw [continuous_iff_continuousAt]; intro K; rw [Metric.continuousAt_iff]; intro ε hε
  have hupper_tendsto : Tendsto (fun r : ℝ ↦ (volume : Measure V).real
      (Metric.cthickening r (K : Set V))) (𝓝 0) (𝓝 ((volume : Measure V).real (K : Set V))) :=
    (ENNReal.continuousAt_toReal K.isCompact.measure_lt_top.ne).tendsto.comp
      (tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure V)) K.isCompact)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hupper_tendsto ε hε
  have hvol_upper : ∀ L : ConvexBody V, dist L K < δ₁ / 2 →
      (volume : Measure V).real (L : Set V) < (volume : Measure V).real (K : Set V) + ε := by
    intro L hLK
    have hsub_thick : (L : Set V) ⊆ Metric.cthickening (δ₁ / 2) (K : Set V) := fun y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hLK
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty K.nonempty
          L.isCompact.isBounded K.isCompact.isBounded)
      exact Metric.mem_cthickening_of_dist_le y z (δ₁ / 2) (K : Set V) hz hyz.le
    have hm := measureReal_mono (μ := (volume : Measure V)) hsub_thick
      (K.isCompact.isBounded.cthickening.measure_lt_top.ne)
    have hclose := hδ₁ (x := δ₁ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; exact half_lt_self hδ₁_pos)
    rw [Real.dist_eq, abs_lt] at hclose; linarith
  by_cases hint : (interior (K : Set V)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have h0 : Continuous fun t : ℝ ↦ (1 - t) ^ Module.finrank ℝ V *
        (volume : Measure V).real (K : Set V) := by fun_prop
    obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.tendsto_nhds_nhds.mp (by simpa using h0.tendsto 0) ε hε
    let t := min (t₀ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos ht₀_pos) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_lt_t0 : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
    refine ⟨min (δ₁ / 2) (t * r₀), lt_min (half_pos hδ₁_pos) (mul_pos ht_pos hr₀_pos),
      fun L hLK ↦ ?_⟩
    have hLK_tr0 : dist L K < t * r₀ := lt_of_lt_of_le hLK (min_le_right _ _)
    have hshrink_eq : (fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V) =
        x₀ +ᵥ ((1 - t) • ((-x₀) +ᵥ (K : Set V))) := by
      ext z; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨(1 - t) • (-x₀ + y), ⟨-x₀ + y, ⟨y, hy, rfl⟩, rfl⟩,
          by rw [← hz]; abel_nf⟩,
        fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hz⟩ ↦ ⟨y, hy, by rw [← hz]; abel_nf⟩⟩
    have hsub_shrink : (fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V) ⊆ (L : Set V) := by
      let S : ConvexBody V :=
        ⟨(fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V), by
          rw [hshrink_eq]; exact ((K.convex.translate (-x₀)).smul (1 - t)).translate x₀,
          K.isCompact.image (by fun_prop), K.nonempty.image _⟩
      change S ≤ L; rw [ConvexBody.le_iff_forall_supportFun_le]; intro f
      rw [ConvexBody.supportFun_le_iff]; rintro _ ⟨y, hy, rfl⟩
      have hK_supp : f y ≤ K.supportFun f := K.apply_le_supportFun f hy
      have hball_supp : f x₀ + r₀ * ‖f‖ ≤ K.supportFun f := by
        have hle : ConvexBody.closedBall x₀ _ hr₀_pos.le ≤ K := by
          change (ConvexBody.closedBall x₀ _ hr₀_pos.le : Set V) ⊆ _
          rwa [ConvexBody.coe_closedBall]
        rw [← ConvexBody.supportFun_closedBall x₀ hr₀_pos.le f]
        exact ConvexBody.le_iff_forall_supportFun_le.mp hle f
      have hKL_supp : K.supportFun f - L.supportFun f ≤ t * r₀ * ‖f‖ := by
        rw [sub_le_iff_le_add']; refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
        obtain ⟨z, hz, hxz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx
          (by rwa [dist_comm] at hLK_tr0)
          (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
            K.isCompact.isBounded L.isCompact.isBounded)
        have hfx : f x = f z + f (x - z) := by rw [map_sub]; ring
        have hbound : f (x - z) ≤ t * r₀ * ‖f‖ :=
          (le_abs_self _).trans <| (f.le_opNorm (x - z)).trans <| by
            rw [mul_comm (t * r₀)]
            exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxz.le) (norm_nonneg f)
        linarith [L.apply_le_supportFun f hz]
      rw [map_add, map_smul, map_sub, smul_eq_mul]; nlinarith
    have hvol_img : (volume : Measure V).real
        ((fun y : V ↦ x₀ + (1 - t) • (y - x₀)) '' (K : Set V)) =
        (1 - t) ^ Module.finrank ℝ V * (volume : Measure V).real (K : Set V) := by
      rw [hshrink_eq, Measure.real, Measure.real, measure_vadd, Measure.addHaar_smul volume (1 - t),
        measure_vadd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_nonneg (pow_nonneg (by linarith) _)]
    have hm : (1 - t) ^ Module.finrank ℝ V * (volume : Measure V).real (K : Set V) ≤
        (volume : Measure V).real (L : Set V) :=
      hvol_img ▸ measureReal_mono hsub_shrink L.isCompact.measure_lt_top.ne
    have hclose := ht₀ (x := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_t0)
    rw [Real.dist_eq, abs_lt] at hclose
    have hup := hvol_upper L (lt_of_lt_of_le hLK (min_le_left _ _))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · have hvolK : (volume : Measure V).real (K : Set V) = 0 := by
      rw [Measure.real, K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hint), ENNReal.toReal_zero]
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun L hLK ↦ ?_⟩
    have hup := hvol_upper L hLK
    rw [Real.dist_eq, hvolK, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- Joint Hausdorff-metric continuity of `ConvexBody.mixedVolume` on
`Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
@[continuity, fun_prop]
theorem continuous_mixedVolume {n : ℕ} :
    Continuous (mixedVolume (n := n)) := by
  unfold mixedVolume
  have hterm (I : Finset (Fin n)) :
      Continuous fun K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          ((∑ i ∈ I, K i : ConvexBody _) : Set _) :=
    continuous_volume_real.comp
      (continuous_finset_sum I fun i _ ↦ continuous_apply i)
  fun_prop

end MixedVolumeDef

/-! ### Translation-free `IsC2Plus` radial volume and spherical integral formula -/

section SmoothIntegralFormula

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

/-- Inner-product support function of a nonnegative scalar multiple `c • K`. -/
theorem innerSupportFun_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (x : E) :
    (c • K).innerSupportFun x = c * K.innerSupportFun x := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

/-- Inner-product support function of a finite Minkowski sum `∑ i ∈ s, K i`. -/
theorem innerSupportFun_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (K : ι → ConvexBody E) (x : E) :
    (∑ i ∈ s, K i).innerSupportFun x = ∑ i ∈ s, (K i).innerSupportFun x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, innerSupportFun_eq_supportFun_toDual, supportFun_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, innerSupportFun_add, ih]

/-- Additivity of `tangentialHessian` for `C²` functions on `E \ {0}` at any nonzero vector `u`. -/
theorem tangentialHessian_add_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h₁ h₂ : E → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set E)) (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set E))
    {u : E} (hu : u ≠ 0) :
    tangentialHessian (fun x ↦ h₁ x + h₂ x) u =
      tangentialHessian h₁ u + tangentialHessian h₂ u := by
  have hev : gradient (fun y ↦ h₁ y + h₂ y) =ᶠ[𝓝 u] fun y ↦ gradient h₁ y + gradient h₂ y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu] with y hy
    have hd₁ : DifferentiableAt ℝ h₁ y :=
      (h₁_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ h₂ y :=
      (h₂_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add]; exact hd₁.hasGradientAt.hasFDerivAt.add hd₂.hasGradientAt.hasFDerivAt)).gradient
  have hg₁ : DifferentiableAt ℝ (gradient h₁) u :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp u
      (((h₁_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
  have hg₂ : DifferentiableAt ℝ (gradient h₂) u :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp u
      (((h₂_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
  have hfderiv : fderiv ℝ (gradient (fun y ↦ h₁ y + h₂ y)) u =
      fderiv ℝ (gradient h₁) u + fderiv ℝ (gradient h₂) u := by
    rw [hev.fderiv_eq]; exact (hg₁.hasFDerivAt.add hg₂.hasFDerivAt).fderiv
  ext v; simp [tangentialHessian_apply, hfderiv]

/-- Scalar homogeneity of `tangentialHessian` for a `C²` function on `E \ {0}` at `u ≠ 0`. -/
theorem tangentialHessian_const_mul_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) (c : ℝ) {u : E} (hu : u ≠ 0) :
    tangentialHessian (fun x ↦ c * h x) u = c • tangentialHessian h u := by
  have hev : gradient (fun y ↦ c * h y) =ᶠ[𝓝 u] fun y ↦ c • gradient h y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu] with y hy
    have hd : DifferentiableAt ℝ h y :=
      (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_smul]; exact hd.hasGradientAt.hasFDerivAt.const_mul c)).gradient
  have hg : DifferentiableAt ℝ (gradient h) u :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp u
      (((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
  have hfderiv : fderiv ℝ (gradient (fun y ↦ c * h y)) u = c • fderiv ℝ (gradient h) u := by
    rw [hev.fderiv_eq]; exact (hg.hasFDerivAt.const_smul c).fderiv
  ext v; simp [tangentialHessian_apply, hfderiv]

/-- Translation invariance of `tangentialHessian` for a `C²` support function on `E \ {0}`. -/
theorem tangentialHessian_vadd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E}
    (hK : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E)) (w : E) {u : E} (hu : u ≠ 0) :
    tangentialHessian (w +ᵥ K).innerSupportFun u = tangentialHessian K.innerSupportFun u := by
  have hlin : ContDiffOn ℝ 2 (fun x : E ↦ ⟪w, x⟫) ({0}ᶜ : Set E) :=
    (InnerProductSpace.toDual ℝ E w).contDiff.contDiffOn
  have hgrad0 : fderiv ℝ (gradient (fun y : E ↦ ⟪w, y⟫)) u = 0 := by
    rw [show gradient (fun y : E ↦ ⟪w, y⟫) = fun _ ↦ w from funext fun _ ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ E w).hasFDerivAt).gradient]
    exact fderiv_const_apply w
  have h0 : tangentialHessian (fun x : E ↦ ⟪w, x⟫) u = 0 := by
    ext v; simp [tangentialHessian_apply, hgrad0]
  rw [show (w +ᵥ K).innerSupportFun = fun x ↦ ⟪w, x⟫ + K.innerSupportFun x from
      funext fun x ↦ innerSupportFun_vadd w K x,
    tangentialHessian_add_of_contDiffOn hlin hK hu, h0, zero_add]

/-- For `n ≥ 1` and `u ∈ S^{n-1}`, the orthogonal complement `(ℝ ∙ u)ᗮ` has dimension `n - 1`. -/
theorem finrank_orth_span_sphere {n : ℕ} (hn : 1 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ = n - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))
  rw [finrank_span_singleton (sphere_val_ne_zero u), finrank_euclideanSpace_fin] at hsum
  omega

/-- Block determinant splitting along `u` and `(ℝ ∙ u)ᗮ` for `u` of unit norm and `T` symmetric
with `T u = 0`. -/
theorem det_smulRight_add_eq_inner_mul_det_orth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E} (hu : ‖u‖ = 1) (g : E) (T : E →L[ℝ] E)
    (hsym : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫) (hTu : T u = 0) :
    LinearMap.det ((innerSL ℝ u).smulRight g + T).toLinearMap = ⟪u, g⟫ * LinearMap.det
      ((((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp T).comp (ℝ ∙ u)ᗮ.subtypeL).toLinearMap) := by
  let W : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let L : E →ₗ[ℝ] E := ((innerSL ℝ u).smulRight g + T).toLinearMap
  have hTw_mem (x : E) : T x ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hsym, hTu, inner_zero_left]
  have hW_inv : W ≤ W.comap L := fun w hw ↦ by
    change ⟪u, w⟫ • g + T w ∈ W
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, zero_smul, zero_add]
    exact hTw_mem w
  rw [LinearMap.det_eq_det_mul_det W L hW_inv]
  have hrest : L.restrict hW_inv =
      (((W.orthogonalProjectionOnto.comp T).comp W.subtypeL).toLinearMap) := by
    ext w; change ⟪u, (w : E)⟫ • g + T (w : E) = W.starProjection (T (w : E))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_smul, zero_add,
      W.starProjection_eq_self_iff.mpr (hTw_mem w)]
  have hquot : W.mapQ W L hW_inv = ⟪u, g⟫ • LinearMap.id := by
    refine Submodule.linearMap_qext W ?_; ext x; change W.mkQ (L x) = ⟪u, g⟫ • W.mkQ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    rw [show L x = ⟪u, x⟫ • g + T x from rfl, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hsym, hTu,
      inner_zero_left, add_zero, real_inner_comm g u]; ring
  have hfinrank : Module.finrank ℝ (E ⧸ W) = 1 := by
    have h1 : Module.finrank ℝ (E ⧸ W) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
      Submodule.finrank_quotient_add_finrank W
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)] at h2
    omega
  rw [hrest, hquot, LinearMap.det_smul, hfinrank, pow_one, LinearMap.det_id, mul_one, mul_comm]

/-- Finite-sum additivity of `tangentialHessian` for `C²` functions on `E \ {0}` at `u ≠ 0`. -/
theorem tangentialHessian_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (I : Finset ι) {F : ι → E → ℝ}
    (hF_diff : ∀ i ∈ I, ContDiffOn ℝ 2 (F i) ({0}ᶜ : Set E)) {u : E} (hu : u ≠ 0) :
    (∑ i ∈ I, tangentialHessian (F i) u) =
      tangentialHessian (fun x ↦ ∑ i ∈ I, F i x) u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hg0 : gradient (fun _ : E ↦ (0 : ℝ)) = 0 := funext fun _ ↦ by simp [gradient]
    ext v; simp [tangentialHessian_apply, hg0]
  | insert a s ha ih =>
    have hs_diff : ContDiffOn ℝ 2 (fun x : E ↦ ∑ i ∈ s, F i x) ({0}ᶜ : Set E) := by
      have hsub : ∀ i ∈ s, ContDiffOn ℝ 2 (F i) ({0}ᶜ : Set E) :=
        fun i hi ↦ hF_diff i (Finset.mem_insert_of_mem hi)
      clear ih ha hF_diff
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const (c := (0 : ℝ))
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [tangentialHessian_add_of_contDiffOn (hF_diff a (Finset.mem_insert_self a s)) hs_diff hu,
      ih fun i hi ↦ hF_diff i (Finset.mem_insert_of_mem hi)]

private lemma continuous_det_tangentialHessian_sum {n : ℕ} {ι : Type*} (I : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_diff : ∀ i ∈ I, ContDiffOn ℝ 2 (F i) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hF_hom : ∀ i ∈ I, ∀ x (c : ℝ), 0 ≤ c → F i (c • x) = c * F i x) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.det
        (∑ i ∈ I, tangentialHessian (F i) (u : EuclideanSpace ℝ (Fin n))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hsum_diff : ContDiffOn ℝ 2 (fun x : E ↦ ∑ i ∈ I, F i x) ({0}ᶜ : Set E) := by
    induction I using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (0 : ℝ))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF_diff a (Finset.mem_insert_self a s)).add
        (ih (fun i hi ↦ hF_diff i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hF_hom i (Finset.mem_insert_of_mem hi)))
  have hsum_hom : ∀ x : E, ∀ c : ℝ, 0 ≤ c → (∑ i ∈ I, F i (c • x)) = c * ∑ i ∈ I, F i x := by
    intro x c hc; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hF_hom i hi x c hc
  have hdet_clm : Continuous (fun T : E →L[ℝ] E ↦ LinearMap.det T.toLinearMap) := by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [show (fun T : E →L[ℝ] E ↦ LinearMap.det T.toLinearMap) =
        fun T ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n,
          ⟪EuclideanSpace.single (σ i) (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫ from
        funext fun T ↦ by
          rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
          simp [LinearMap.toMatrix_apply, b, EuclideanSpace.inner_single_left]]
    fun_prop
  have hfderiv_cont : ContinuousOn (fun x : E ↦
      fderiv ℝ (gradient (fun y ↦ ∑ i ∈ I, F i y)) x) ({0}ᶜ : Set E) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (fun _ hx ↦ ((hsum_diff.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
        le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      le_rfl
  rw [show (fun u : Metric.sphere (0 : E) 1 ↦
        LinearMap.det (∑ i ∈ I, tangentialHessian (F i) (u : E))) =
      fun u : Metric.sphere (0 : E) 1 ↦
        LinearMap.det ((innerSL ℝ (u : E)).smulRight (u : E) +
          fderiv ℝ (gradient (fun y ↦ ∑ i ∈ I, F i y)) (u : E)).toLinearMap from
      funext fun u ↦ by
        rw [tangentialHessian_finset_sum I hF_diff (sphere_val_ne_zero u)]
        have hdet := det_smulRight_add_eq_inner_mul_det_orth (norm_eq_of_mem_sphere u) (u : E)
          (fderiv ℝ (gradient (fun y ↦ ∑ i ∈ I, F i y)) (u : E))
          (inner_fderiv_gradient_symm hsum_diff (sphere_val_ne_zero u))
          (fderiv_gradient_self hsum_diff hsum_hom (sphere_val_ne_zero u))
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, one_mul,
          ← tangentialHessian_def] at hdet
        exact hdet.symm]
  exact hdet_clm.comp (((((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂).comp
      (((innerSL ℝ (E := E)).continuous).prodMk continuous_id)).comp continuous_subtypeVal).add
    (hfderiv_cont.comp_continuous continuous_subtypeVal sphere_val_ne_zero))

private lemma linearMap_mixedDiscriminant_reindex {W : Type*} [AddCommGroup W] [Module ℝ W]
    {m : ℕ} (hm : Module.finrank ℝ W = m)
    (T : Fin m → W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (fun i ↦ T (finCongr hm i)) =
      (1 / (m.factorial : ℝ)) *
        ∑ I : Finset (Fin m), (-1 : ℝ) ^ (m - I.card) *
          LinearMap.det (∑ j ∈ I, T j) := by
  subst hm; rfl

/-- Multinomial expansion of `LinearMap.det` along an index equivalence `finrank ℝ W = m`. -/
theorem det_sum_smul_eq_sum_linearMap_mixedDiscriminant {W : Type*} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] {m k : ℕ} (hm : Module.finrank ℝ W = m)
    (t : Fin k → ℝ) (T : Fin k → W →ₗ[ℝ] W) :
    LinearMap.det (∑ r : Fin k, t r • T r) =
      ∑ j : Fin m → Fin k,
        LinearMap.mixedDiscriminant (fun i ↦ T (j (finCongr hm i))) * ∏ i : Fin m, t (j i) := by
  subst hm
  let b := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix b, map_sum]
  simp_rw [map_smul]
  rw [Matrix.det_sum_smul_eq_sum_mixedDiscriminant]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  exact (LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b (fun i ↦ T (j i))).symm

/-- Spherical continuity of `LinearMap.mixedDiscriminant` applied to an `(n - 1)`-tuple of
tangential Hessians of `C²` positively 1-homogeneous functions on `EuclideanSpace ℝ (Fin n) \ {0}`.
-/
theorem continuous_mixedDiscriminant_tangentialHessian {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (n - 1) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_diff : ∀ j, ContDiffOn ℝ 2 (F j) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hF_hom : ∀ j x (c : ℝ), 0 ≤ c → F j (c • x) = c * F j x) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.mixedDiscriminant
        (fun i ↦ tangentialHessian
          (F (finCongr (finrank_orth_span_sphere hn u) i))
          (u : EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have hrew (u : S) :
      LinearMap.mixedDiscriminant
          (fun i ↦ tangentialHessian (F (finCongr (finrank_orth_span_sphere hn u) i)) (u : E)) =
        (1 / ((n - 1).factorial : ℝ)) *
          ∑ I : Finset (Fin (n - 1)), (-1 : ℝ) ^ ((n - 1) - I.card) *
            LinearMap.det (∑ j ∈ I, tangentialHessian (F j) (u : E)) :=
    linearMap_mixedDiscriminant_reindex (finrank_orth_span_sphere hn u)
      (fun j ↦ tangentialHessian (F j) (u : E))
  simp_rw [hrew]
  have hterm (I : Finset (Fin (n - 1))) :
      Continuous fun u : S ↦ LinearMap.det (∑ j ∈ I, tangentialHessian (F j) (u : E)) :=
    continuous_det_tangentialHessian_sum I (fun j _ ↦ hF_diff j) (fun j _ ↦ hF_hom j)
  fun_prop

private lemma smul_closedUnitBall_eq_closedBall {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (ε • (closedUnitBall (EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)))) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
  rw [coe_closedUnitBall]
  ext y; simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ by
      rw [← hy, norm_smul, Real.norm_of_nonneg hε.le]; exact mul_le_of_le_one_right hε.le hz,
    fun hy ↦ ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε.ne' y⟩⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_le_iff₀ hε, mul_one]
  exact hy

private lemma dist_smul_closedUnitBall_zero_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    dist (ε • closedUnitBall (EuclideanSpace ℝ (Fin n))) 0 ≤ ε := by
  refine hausdorffDist_le_of_mem_dist hε ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨0, by simp, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_of_le_one_right hε (mem_closedUnitBall.mp hy)
  · rintro y hy
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        (closedUnitBall (EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [coe_closedUnitBall, Metric.mem_closedBall, dist_self]; exact zero_le_one
    exact ⟨0, ⟨0, h0, smul_zero _⟩, by rw [dist_self]; exact hε⟩

private lemma tendsto_add_inv_smul_closedUnitBall {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Tendsto (fun k : ℕ ↦ K + ((k : ℝ) + 1)⁻¹ • closedUnitBall (EuclideanSpace ℝ (Fin n)))
      atTop (𝓝 K) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hnn : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
  have hlt : ((k : ℝ) + 1)⁻¹ < δ := by
    have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
  have hd := ConvexBody.dist_add_add_le K
    (((k : ℝ) + 1)⁻¹ • closedUnitBall (EuclideanSpace ℝ (Fin n))) K 0
  rw [add_zero, dist_self, zero_add] at hd
  exact (hd.trans (dist_smul_closedUnitBall_zero_le hnn)).trans_lt hlt

private lemma continuous_det_tangentialHessian_add_smul {n : ℕ} (hn : 1 ≤ n)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁_diff : ContDiffOn ℝ 2 h₁ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (h₂_diff : ContDiffOn ℝ 2 h₂ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (h₁_hom : ∀ x (c : ℝ), 0 ≤ c → h₁ (c • x) = c * h₁ x)
    (h₂_hom : ∀ x (c : ℝ), 0 ≤ c → h₂ (c • x) = c * h₂ x) (t : ℝ) :
    Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.det
        (tangentialHessian h₁ (u : EuclideanSpace ℝ (Fin n)) +
          t • tangentialHessian h₂ (u : EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let F : Fin 2 → E → ℝ := fun r ↦ if r = 0 then h₁ else h₂
  have hrew (u : S) :
      LinearMap.det (tangentialHessian h₁ (u : E) + t • tangentialHessian h₂ (u : E)) =
        ∑ j : Fin (n - 1) → Fin 2,
          LinearMap.mixedDiscriminant
              (fun i ↦ tangentialHessian
                (F (j (finCongr (finrank_orth_span_sphere hn u) i))) (u : E)) *
            ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else t) := by
    have hsum :
        tangentialHessian h₁ (u : E) + t • tangentialHessian h₂ (u : E) =
          ∑ r : Fin 2, (if r = 0 then (1 : ℝ) else t) • tangentialHessian (F r) (u : E) := by
      rw [Fin.sum_univ_two]; simp [F]
    rw [hsum, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hn u)]
  simp_rw [hrew]
  have hterm (j : Fin (n - 1) → Fin 2) :
      Continuous fun u : S ↦
        LinearMap.mixedDiscriminant
          (fun i ↦ tangentialHessian
            (F (j (finCongr (finrank_orth_span_sphere hn u) i))) (u : E)) :=
    continuous_mixedDiscriminant_tangentialHessian hn
      (F := fun i ↦ F (j i))
      (fun i ↦ by by_cases h : j i = 0 <;> simp [F, h, h₁_diff, h₂_diff])
      (fun i x c hc ↦ by by_cases h : j i = 0 <;> simp [F, h, h₁_hom x c hc, h₂_hom x c hc])
  fun_prop

private lemma volume_real_add_smul_closedUnitBall_and_inner_zero {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (K : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((((-x₀) +ᵥ K) + ε • closedUnitBall (EuclideanSpace ℝ (Fin n)) :
            ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) + ε) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) +
              ε • LinearMap.id)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  let D (u : S) := LinearMap.det (tangentialHessian K.innerSupportFun (u : E) + ε • LinearMap.id)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hB_diff : ContDiffOn ℝ 2 (closedUnitBall E).innerSupportFun ({0}ᶜ : Set E) :=
    (isC2Plus_iff.mp (isC2Plus_closedUnitBall n)).1
  let K₀ : ConvexBody E := (-x₀) +ᵥ K
  have hK₀ : K₀.IsC2Plus := hK.vadd (-x₀)
  have hK₀_diff : ContDiffOn ℝ 2 K₀.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK₀).1
  have h0_mem : (0 : E) ∈ (K₀ : Set E) := by
    rw [coe_vadd, Set.mem_vadd_set]; exact ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hcont_D : Continuous D := by
    simpa [D, E, tangentialHessian_closedUnitBall] using
      continuous_det_tangentialHessian_add_smul hn hK_diff hB_diff
        (fun x c hc ↦ K.innerSupportFun_smul_of_nonneg x hc)
        (fun x c hc ↦ (closedUnitBall E).innerSupportFun_smul_of_nonneg x hc) ε
  let M₁ : ConvexBody E := K₀ + ε • closedUnitBall E
  have hM₁_c2 : M₁.IsC2Plus := hK₀.add ((isC2Plus_closedUnitBall n).smul hε)
  have hM₁_diff : ContDiffOn ℝ 2 M₁.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hM₁_c2).1
  have h0_int₁ : (0 : E) ∈ interior (M₁ : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 hε) fun y hy ↦ ?_
    change y ∈ (K₀ : Set E) + ε • (closedUnitBall E : Set E)
    rw [smul_closedUnitBall_eq_closedBall hε]; exact ⟨0, h0_mem, y, hy, zero_add y⟩
  have hM₁_hess (u : S) :
      tangentialHessian M₁.innerSupportFun (u : E) =
        tangentialHessian K.innerSupportFun (u : E) + ε • LinearMap.id := by
    have hsm_diff : ContDiffOn ℝ 2 (ε • closedUnitBall E).innerSupportFun ({0}ᶜ : Set E) :=
      (isC2Plus_iff.mp ((isC2Plus_closedUnitBall n).smul hε)).1
    rw [show M₁.innerSupportFun =
        fun x ↦ K₀.innerSupportFun x + (ε • closedUnitBall E).innerSupportFun x from
        funext (innerSupportFun_add _ _),
      tangentialHessian_add_of_contDiffOn hK₀_diff hsm_diff (sphere_val_ne_zero u),
      tangentialHessian_vadd hK_diff (-x₀) (sphere_val_ne_zero u),
      show (ε • closedUnitBall E).innerSupportFun =
          fun x ↦ ε * (closedUnitBall E).innerSupportFun x from
        funext (innerSupportFun_smul hε.le _),
      tangentialHessian_const_mul_of_contDiffOn hB_diff ε (sphere_val_ne_zero u),
      tangentialHessian_closedUnitBall u]
  have hM₁_supp (u : S) : M₁.innerSupportFun (u : E) = K₀.innerSupportFun (u : E) + ε := by
    rw [innerSupportFun_add K₀ (ε • closedUnitBall E) (u : E),
      innerSupportFun_smul hε.le (closedUnitBall E) (u : E),
      innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u, mul_one]
  have hvol₁ := hM₁_c2.volume_real_eq_integral_det_tangentialHessian hn h0_int₁
  simp_rw [hM₁_supp, hM₁_hess] at hvol₁
  set δ : ℝ := ε / (2 * (‖x₀‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  let M₃ : ConvexBody E := (δ • x₀) +ᵥ M₁
  have h0_int₃ : (0 : E) ∈ interior (M₃ : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (half_pos hε)) fun y hy ↦ ?_
    rw [coe_vadd, Set.mem_vadd_set]
    refine ⟨-(δ • x₀) + y, ?_, by rw [vadd_eq_add]; abel⟩
    change -(δ • x₀) + y ∈ (K₀ : Set E) + ε • (closedUnitBall E : Set E)
    rw [smul_closedUnitBall_eq_closedBall hε]; refine ⟨0, h0_mem, -(δ • x₀) + y, ?_, zero_add _⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    have hδx : ‖δ • x₀‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      simp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg x₀]
    calc ‖-(δ • x₀) + y‖ ≤ ‖-(δ • x₀)‖ + ‖y‖ := norm_add_le _ _
      _ = ‖δ • x₀‖ + ‖y‖ := by rw [norm_neg]
      _ ≤ ε / 2 + ε / 2 := add_le_add hδx hy
      _ = ε := add_halves ε
  have hvol₃ := (hM₁_c2.vadd (δ • x₀)).volume_real_eq_integral_det_tangentialHessian hn h0_int₃
  have hvol_eq : (volume : Measure E).real (M₃ : Set E) = (volume : Measure E).real (M₁ : Set E) :=
    by rw [coe_vadd, Measure.real, Measure.real, measure_vadd]
  have hM₃_hess (u : S) : tangentialHessian M₃.innerSupportFun (u : E) =
      tangentialHessian K.innerSupportFun (u : E) + ε • LinearMap.id := by
    rw [tangentialHessian_vadd hM₁_diff (δ • x₀) (sphere_val_ne_zero u), hM₁_hess u]
  have hM₃_supp (u : S) : M₃.innerSupportFun (u : E) =
      δ * ⟪x₀, (u : E)⟫ + (K₀.innerSupportFun (u : E) + ε) := by
    rw [innerSupportFun_vadd, real_inner_smul_left, hM₁_supp u]
  rw [show (∫ u : S, M₃.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian M₃.innerSupportFun (u : E)) ∂σ) =
      ∫ u : S, (δ * ⟪x₀, (u : E)⟫ + (K₀.innerSupportFun (u : E) + ε)) * D u ∂σ from
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [hM₃_supp u, hM₃_hess u])] at hvol₃
  have hint_x : Integrable (fun u : S ↦ ⟪x₀, (u : E)⟫ * D u) σ :=
    ((continuous_const.inner continuous_subtypeVal).mul hcont_D).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_K0 : Integrable (fun u : S ↦ (K₀.innerSupportFun (u : E) + ε) * D u) σ :=
    (((hK₀_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero).add
      continuous_const).mul hcont_D).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_K : Integrable (fun u : S ↦ (K.innerSupportFun (u : E) + ε) * D u) σ :=
    (((hK_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero).add
      continuous_const).mul hcont_D).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit :
      ∫ u : S, (δ * ⟪x₀, (u : E)⟫ + (K₀.innerSupportFun (u : E) + ε)) * D u ∂σ =
        δ * (∫ u : S, ⟪x₀, (u : E)⟫ * D u ∂σ) +
          ∫ u : S, (K₀.innerSupportFun (u : E) + ε) * D u ∂σ := by
    rw [show (fun u : S ↦ (δ * ⟪x₀, (u : E)⟫ + (K₀.innerSupportFun (u : E) + ε)) * D u) =
        fun u : S ↦ δ * (⟪x₀, (u : E)⟫ * D u) + (K₀.innerSupportFun (u : E) + ε) * D u from
        funext fun _ ↦ by ring,
      integral_add (hint_x.const_mul δ) hint_K0, integral_const_mul]
  rw [hvol_eq, hvol₁] at hvol₃
  have hlin := mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hvol₃.symm
  rw [hsplit] at hlin
  have hx0_zero : ∫ u : S, ⟪x₀, (u : E)⟫ * D u ∂σ = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hδ_pos.ne'
  change (volume : Measure E).real (M₁ : Set E) = (1 / (n : ℝ)) *
    ∫ u : S, (K.innerSupportFun (u : E) + ε) * D u ∂σ
  rw [hvol₁]; congr 1
  change ∫ u : S, (K₀.innerSupportFun (u : E) + ε) * D u ∂σ =
    ∫ u : S, (K.innerSupportFun (u : E) + ε) * D u ∂σ
  rw [show (fun u : S ↦ (K₀.innerSupportFun (u : E) + ε) * D u) =
      fun u : S ↦ (K.innerSupportFun (u : E) + ε) * D u - ⟪x₀, (u : E)⟫ * D u from
      funext fun u ↦ by
        rw [show K₀.innerSupportFun (u : E) = ⟪-x₀, (u : E)⟫ + K.innerSupportFun (u : E) from
          innerSupportFun_vadd (-x₀) K (u : E), inner_neg_left]; ring,
    integral_sub hint_K hint_x, hx0_zero, sub_zero]

/-- **Translation-free $n$-dimensional radial volume integral formula**: for `n ≥ 1` and any
`C²_+` convex body `K` in `EuclideanSpace ℝ (Fin n)` (without requiring `0 ∈ interior K`),
`volume.real K = (1 / n) * ∫ u : S^{n-1}, h_K(u) * det (tangentialHessian h_K u) dσ(u)`. -/
theorem IsC2Plus.volume_real_eq_integral {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (K : Set (EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  have hB_diff : ContDiffOn ℝ 2 (closedUnitBall E).innerSupportFun ({0}ᶜ : Set E) :=
    (isC2Plus_iff.mp (isC2Plus_closedUnitBall n)).1
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLHS : Tendsto (fun k : ℕ ↦ (volume : Measure E).real
      ((((-x₀) +ᵥ K) + ((k : ℝ) + 1)⁻¹ • closedUnitBall E : ConvexBody E) : Set E))
      atTop (𝓝 ((volume : Measure E).real (K : Set E))) := by
    rw [show (volume : Measure E).real (K : Set E) =
        (volume : Measure E).real (((-x₀) +ᵥ K : ConvexBody E) : Set E) by
      rw [coe_vadd, Measure.real, Measure.real, measure_vadd]]
    exact continuous_volume_real.continuousAt.tendsto.comp
      (tendsto_add_inv_smul_closedUnitBall ((-x₀) +ᵥ K))
  let F : Fin 2 → E → ℝ :=
    fun r ↦ if r = 0 then K.innerSupportFun else (closedUnitBall E).innerSupportFun
  let D_md (j : Fin (n - 1) → Fin 2) (u : S) : ℝ :=
    LinearMap.mixedDiscriminant
      (fun i ↦ tangentialHessian (F (j (finCongr (finrank_orth_span_sphere hn u) i))) (u : E))
  have hcont_hK : Continuous fun u : S ↦ K.innerSupportFun (u : E) :=
    hK_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hcont_md (j : Fin (n - 1) → Fin 2) : Continuous (D_md j) :=
    continuous_mixedDiscriminant_tangentialHessian hn (F := fun i ↦ F (j i))
      (fun i ↦ by by_cases h : j i = 0 <;> simp [F, h, hK_diff, hB_diff])
      (fun i x c hc ↦ by
        by_cases h : j i = 0 <;>
          simp [F, h, K.innerSupportFun_smul_of_nonneg x hc,
            (closedUnitBall E).innerSupportFun_smul_of_nonneg x hc])
  let G (ε : ℝ) (u : S) : ℝ :=
    (K.innerSupportFun (u : E) + ε) *
      ∑ j : Fin (n - 1) → Fin 2, D_md j u * ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else ε)
  have hG_eq (ε : ℝ) (u : S) :
      (K.innerSupportFun (u : E) + ε) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E) + ε • LinearMap.id) =
        G ε u := by
    congr 1
    have hsum :
        tangentialHessian K.innerSupportFun (u : E) + ε • LinearMap.id =
          ∑ r : Fin 2, (if r = 0 then (1 : ℝ) else ε) • tangentialHessian (F r) (u : E) := by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_smul, one_ne_zero, F]
      rw [tangentialHessian_closedUnitBall u]
    rw [hsum, det_sum_smul_eq_sum_linearMap_mixedDiscriminant (finrank_orth_span_sphere hn u)]
  have hRHS : Tendsto (fun k : ℕ ↦ (1 / (n : ℝ)) * ∫ u : S, G ((k : ℝ) + 1)⁻¹ u ∂σ)
      atTop (𝓝 ((1 / (n : ℝ)) * ∫ u : S, G 0 u ∂σ)) := by
    refine Tendsto.const_mul _ ?_
    obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_hK.continuousOn
    obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn
      (show Continuous fun u : S ↦ ∑ j : Fin (n - 1) → Fin 2, |D_md j u| by
        have := fun j ↦ (hcont_md j).abs; fun_prop).continuousOn
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max B₀ 0 + 1) * max B₁ 0)
      (fun k ↦ (show Continuous (G ((k : ℝ) + 1)⁻¹) by fun_prop).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · have hε_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hε_nn : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · calc |K.innerSupportFun (u : E) + ((k : ℝ) + 1)⁻¹|
            ≤ |K.innerSupportFun (u : E)| + |((k : ℝ) + 1)⁻¹| := abs_add_le _ _
          _ ≤ max B₀ 0 + 1 := add_le_add
              ((Real.norm_eq_abs _ ▸ hB₀ u (mem_univ u)).trans (le_max_left _ _))
              (by rwa [abs_of_nonneg hε_nn])
      · calc |∑ j : Fin (n - 1) → Fin 2, _|
            ≤ ∑ j : Fin (n - 1) → Fin 2,
                |D_md j u * ∏ i : Fin (n - 1), (if j i = 0 then (1 : ℝ) else ((k : ℝ) + 1)⁻¹)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (n - 1) → Fin 2, |D_md j u| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              refine mul_le_of_le_one_right (abs_nonneg _) ?_
              rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
                by_cases h : j i = 0 <;> simp [h, hε_nn])]
              exact Finset.prod_le_one₀
                (fun i _ ↦ by by_cases h : j i = 0 <;> simp [h, hε_nn])
                (fun i _ ↦ by by_cases h : j i = 0 <;> simp [h, hε_le])
          _ ≤ max B₁ 0 := by
              have h := hB₁ u (mem_univ u)
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h
              exact h.trans (le_max_left _ _)
    · have hfac (j : Fin (n - 1) → Fin 2) (i : Fin (n - 1)) :
          Continuous fun ε : ℝ ↦ if j i = 0 then (1 : ℝ) else ε := by
        by_cases h : j i = 0
        · simpa [h] using continuous_const
        · simpa [h] using continuous_id'
      exact (show Continuous fun ε : ℝ ↦ G ε u by
        dsimp only [G]; fun_prop).continuousAt.tendsto.comp hinv
  have hRHS' : Tendsto (fun k : ℕ ↦ (volume : Measure E).real
      ((((-x₀) +ᵥ K) + ((k : ℝ) + 1)⁻¹ • closedUnitBall E : ConvexBody E) : Set E))
      atTop (𝓝 ((1 / (n : ℝ)) * ∫ u : S, K.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E)) ∂σ)) := by
    have hG0 (u : S) : G 0 u = K.innerSupportFun (u : E) *
        LinearMap.det (tangentialHessian K.innerSupportFun (u : E)) := by
      simpa using (hG_eq 0 u).symm
    simp_rw [hG0] at hRHS
    exact hRHS.congr fun k ↦ by
      rw [volume_real_add_smul_closedUnitBall_and_inner_zero hn hK hx₀ (by positivity)]
      simp_rw [hG_eq]; rfl
  exact tendsto_nhds_unique hLHS hRHS'


end SmoothIntegralFormula

/-! ### Concrete evaluation witness in `ℝ²` -/

section Witnesses

/-- The $2$-dimensional unit-ball volume is $\kappa_2 = \pi$. -/
@[simp, grind =]
theorem unitBallVol_two : unitBallVol 2 = Real.pi := by
  rw [unitBallVol_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  norm_num

/-- Concrete planar witness: the mixed volume of two copies of the closed Euclidean unit disk
`closedUnitBall (EuclideanSpace ℝ (Fin 2))` equals `Real.pi`. -/
theorem mixedVolume_closedUnitBall_fin_two :
    mixedVolume (fun _ : Fin 2 ↦ closedUnitBall (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [mixedVolume_def]
  have hsets : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hpair : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htwo :
      closedUnitBall (EuclideanSpace ℝ (Fin 2)) + closedUnitBall (EuclideanSpace ℝ (Fin 2)) =
        (2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 2)) := by
    ext x
    rw [coe_add, coe_smul, smul_closedUnitBall_eq_closedBall two_pos, coe_closedUnitBall]
    simp only [Set.mem_add, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ by
        rw [← h]; exact (norm_add_le a b).trans (by linarith),
      fun hx ↦ ⟨(2 : ℝ)⁻¹ • x, ?_, (2 : ℝ)⁻¹ • x, ?_, by module⟩⟩
    all_goals rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hvol0 :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      ({(0 : EuclideanSpace ℝ (Fin 2))} : Set _) = 0
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  have hvol2 :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 2)) : ConvexBody _) : Set _) =
        4 * Real.pi := by
    rw [coe_smul, smul_closedUnitBall_eq_closedBall two_pos, Measure.real,
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ← Measure.real, ← unitBallVol_def, unitBallVol_two]
    ring
  rw [hsets, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    Finset.card_empty, Finset.card_singleton, hpair, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair h01, htwo, hvol0, volume_real_closedUnitBall_eq, unitBallVol_two, hvol2]
  norm_num; ring

end Witnesses

end ConvexBody
