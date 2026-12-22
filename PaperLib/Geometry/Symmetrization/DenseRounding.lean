module

public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.Geometry.Symmetrization.Nikodym

import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Continuity
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Moment

/-!
# Hausdorff Continuity, Measurability, and Dense Steiner Rounding

This module develops the Hausdorff-metric continuity and Borel measurability of volume radius,
moment of inertia, Minkowski symmetrization, and Steiner symmetrization on `ConvexBody E`,
and proves single-body dense Steiner rounding (Bianchi–Klain–Lutwak–Yang–Zhang), its symmetric
ball-sandwich corollary, and an abstract deterministic Lyapunov rounding criterion for iterated
Steiner symmetrizations.

## Main declarations

- `ConvexBody.continuous_volumeRadius`,
  `ConvexBody.tendsto_volume_real_symmDiff_of_tendsto`,
  `ConvexBody.tendsto_volume_symmDiff_of_tendsto`,
  `ConvexBody.abs_momentOfInertia_sub_le`, `ConvexBody.continuous_momentOfInertia`:
  Hausdorff continuity of volume radius, symmetric-difference measure, and second
  moment of inertia on `ConvexBody E`.
- `ConvexBody.dist_minkowskiSymmetral_le`, `ConvexBody.continuous_minkowskiSymmetral_sphere`:
  quantitative and topological joint continuity of Minkowski symmetrization on
  `Metric.sphere (0 : E) 1 × ConvexBody E`.
- `ConvexBody.continuousAt_steinerSymmetral_of_interior_nonempty`,
  `ConvexBody.continuous_steinerSymmetral_of_interior_nonempty`: joint continuity of closed convex
  Steiner symmetrization at every `(u₀, K₀)` where `K₀` has nonempty interior.
- `ConvexBody.measurable_steinerSymmetral_sphere`: joint Borel measurability of closed convex
  Steiner symmetrization on all of `Metric.sphere (0 : E) 1 × ConvexBody E` (without any interior
  hypothesis), via monotone outer approximation `K + closedBall 0 (1 / (m + 1))`.
- `ConvexBody.exists_momentOfInertia_steinerSymmetral_lt_of_ne_closedBall`,
  `ConvexBody.exists_mem_dense_momentOfInertia_steinerSymmetral_lt`: strict moment-of-inertia
  decrease for any full-dimensional non-ball along a direction in any dense subset of the sphere.
- `ConvexBody.exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense`,
  `ConvexBody.exists_iteratedSteinerSymmetral_sandwich_of_dense`: Bianchi–Klain–Lutwak–Yang–Zhang
  single-body dense Steiner rounding and its symmetric ball-sandwich corollary.
- `ConvexBody.tendsto_iteratedSteinerSymmetral_of_frequently_ball_drop`: deterministic Lyapunov
  convergence criterion for iterated Steiner symmetrization sequences.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace ConvexBody

section PrivateBasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def toNonemptyCompactsAux (K : ConvexBody E) : NonemptyCompacts E :=
  ⟨⟨K.carrier, K.isCompact'⟩, K.nonempty'⟩

private lemma isometry_toNonemptyCompactsAux : Isometry (toNonemptyCompactsAux (E := E)) :=
  fun _ _ ↦ by rw [edist_dist, edist_dist]; rfl

private lemma isClosed_range_toNonemptyCompactsAux :
    IsClosed (Set.range (toNonemptyCompactsAux (E := E))) := by
  have hrange : Set.range (toNonemptyCompactsAux (E := E)) =
      {A : NonemptyCompacts E | Convex ℝ (A : Set E)} := by
    ext A
    exact ⟨by rintro ⟨K, rfl⟩; exact K.convex, fun hA ↦ ⟨⟨A, hA, A.isCompact, A.nonempty⟩, rfl⟩⟩
  rw [hrange, ← isSeqClosed_iff_isClosed]
  intro Aseq A hAseq hlim x hx y hy a b ha hb hab
  rw [Metric.tendsto_nhds] at hlim
  rw [A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  obtain ⟨n, hn⟩ := (hlim (ε / 2) (half_pos hε)).exists
  have hd1 : dist A (Aseq n) < ε / 2 := by rwa [dist_comm]
  obtain ⟨xn, hxn, dxn⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd1 (edist_ne_top A (Aseq n))
  obtain ⟨yn, hyn, dyn⟩ := exists_dist_lt_of_hausdorffDist_lt hy hd1 (edist_ne_top A (Aseq n))
  obtain ⟨z, hz, dz⟩ := exists_dist_lt_of_hausdorffDist_lt
    (hAseq n hxn hyn ha hb hab) hn (edist_ne_top (Aseq n) A)
  refine (infDist_le_dist_of_mem hz).trans ((dist_triangle _ (a • xn + b • yn) z).trans ?_)
  have hcomb : dist (a • x + b • y) (a • xn + b • yn) ≤ a * dist x xn + b * dist y yn := by
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      ← dist_eq_norm, ← dist_eq_norm]
  calc dist (a • x + b • y) (a • xn + b • yn) + dist (a • xn + b • yn) z
      ≤ a * dist x xn + b * dist y yn + dist (a • xn + b • yn) z := by gcongr
    _ ≤ a * (ε / 2) + b * (ε / 2) + ε / 2 := by gcongr
    _ = ε := by linear_combination (ε / 2) * hab

private lemma subset_add_closedBall_of_dist_lt {K L : ConvexBody E} {ε : ℝ}
    (hdist : dist L K < ε) : (L : Set E) ⊆ (K : Set E) + Metric.closedBall (0 : E) ε := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hdist hausdorffEDist_ne_top
  exact ⟨y, hy, x - y, by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hxy.le,
    add_sub_cancel y x⟩

private lemma circumradius_le_of_dist_lt {K L : ConvexBody E} {ε : ℝ}
    (hdist : dist L K < ε) : L.circumradius ≤ K.circumradius + ε := by
  refine L.circumradius_le_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := subset_add_closedBall_of_dist_lt hdist hx
  exact (norm_add_le y z).trans
    (add_le_add (K.norm_le_circumradius hy) (mem_closedBall_zero_iff.mp hz))

private lemma circumradius_iteratedSteinerSymmetral_le (K : ConvexBody E) (u : ℕ → E) (n : ℕ) :
    (K.iteratedSteinerSymmetral u n).circumradius ≤ K.circumradius := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ((K.iteratedSteinerSymmetral u k).circumradius_steinerSymmetral_le _).trans ih

private lemma subset_of_tendsto_convexBody {A : ℕ → ConvexBody E} {M : ConvexBody E} {C : Set E}
    (hlim : Tendsto A atTop (𝓝 M)) (hC : IsClosed C) (hsub : ∀ᶠ k in atTop, (A k : Set E) ⊆ C) :
    (M : Set E) ⊆ C := by
  intro x hx
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk_dist, hk_sub⟩ := (((Metric.tendsto_nhds.mp hlim) ε hε).and hsub).exists
  have hMA : dist M (A k) < ε := by rwa [dist_comm]
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hMA hausdorffEDist_ne_top
  exact ⟨y, hk_sub hy, hxy⟩

private lemma superset_of_tendsto_convexBody {A : ℕ → ConvexBody E} {M K : ConvexBody E}
    (hlim : Tendsto A atTop (𝓝 M)) (hsub : ∀ k, K ≤ A k) : K ≤ M := by
  intro x hx
  rw [← SetLike.mem_coe, ← M.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (hsub k hx) hk hausdorffEDist_ne_top
  exact ⟨y, hy, hxy⟩

private lemma false_of_tendsto_of_ge_dist {A : ℕ → ConvexBody E} {M : ConvexBody E} {ε : ℝ}
    (hε : 0 < ε) (hlim : Tendsto A atTop (𝓝 M)) (hge : ∀ k, ε ≤ dist (A k) M) : False := by
  have hdist : Tendsto (fun k ↦ dist (A k) M) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, dist_self] using
      (continuous_id.dist (continuous_const (y := M))).continuousAt.tendsto.comp hlim
  linarith [ge_of_tendsto' hdist hge]

private lemma norm_orthReflection_sub_le {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    ‖EuclideanGeometry.orthReflection u x - EuclideanGeometry.orthReflection v x‖ ≤
      4 * ‖u - v‖ * ‖x‖ := by
  rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one hu,
    EuclideanGeometry.orthReflection_apply_of_norm_eq_one hv]
  have hsub : (x - (2 * ⟪u, x⟫_ℝ) • u) - (x - (2 * ⟪v, x⟫_ℝ) • v) =
      (2 * ⟪v - u, x⟫_ℝ) • v + (2 * ⟪u, x⟫_ℝ) • (v - u) := by
    rw [inner_sub_left]; module
  rw [hsub]
  calc ‖(2 * ⟪v - u, x⟫_ℝ) • v + (2 * ⟪u, x⟫_ℝ) • (v - u)‖
      ≤ ‖(2 * ⟪v - u, x⟫_ℝ) • v‖ + ‖(2 * ⟪u, x⟫_ℝ) • (v - u)‖ := norm_add_le _ _
    _ = 2 * |⟪v - u, x⟫_ℝ| * ‖v‖ + 2 * |⟪u, x⟫_ℝ| * ‖v - u‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (‖v - u‖ * ‖x‖) * 1 + 2 * (‖u‖ * ‖x‖) * ‖v - u‖ := by
        rw [hv]; gcongr
        · exact abs_real_inner_le_norm (v - u) x
        · exact abs_real_inner_le_norm u x
    _ = 4 * ‖u - v‖ * ‖x‖ := by rw [hu, norm_sub_rev]; ring

end PrivateBasicHelpers

section PrivateCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isCompact_setOf_subset_closedBall (R : ℝ) :
    IsCompact {K : ConvexBody E | (K : Set E) ⊆ Metric.closedBall (0 : E) R} :=
  Topology.IsClosedEmbedding.isCompact_preimage
    ⟨isometry_toNonemptyCompactsAux.isEmbedding, isClosed_range_toNonemptyCompactsAux⟩
    (NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : E) R))

private lemma exists_subseq_tendsto_of_circumradius_le {K : ℕ → ConvexBody E} {R : ℝ}
    (hbdd : ∀ n, (K n).circumradius ≤ R) :
    ∃ (L : ConvexBody E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L, _, φ, hφ, hlim⟩ := (isCompact_setOf_subset_closedBall R).tendsto_subseq
    fun n x hx ↦ mem_closedBall_zero_iff.mpr ((K n).norm_le_circumradius hx |>.trans (hbdd n))
  exact ⟨L, φ, hφ, hlim⟩

private lemma interior_nonempty_of_volume_real_pos [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hpos : 0 < volume.real (K : Set E)) :
    (interior (K : Set E)).Nonempty := by
  have hv : 0 < volume (K : Set E) := pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  exact K.convex.addHaar_pos_iff_interior_nonempty.mp hv

private lemma interior_nonempty_of_volume_real_eq [MeasurableSpace E] [BorelSpace E]
    {K L : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (hvol : volume.real (L : Set E) = volume.real (K : Set E)) :
    (interior (L : Set E)).Nonempty :=
  interior_nonempty_of_volume_real_pos (hvol ▸ ENNReal.toReal_pos
    (K.convex.addHaar_pos_iff_interior_nonempty.mpr hK).ne' K.isCompact.measure_lt_top.ne)

private lemma eq_of_ae_eq_of_interior_nonempty [MeasurableSpace E] [BorelSpace E]
    {K L : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    (hae : (K : Set E) =ᵐ[volume] (L : Set E)) : K = L := by
  have hL_int : (interior (L : Set E)).Nonempty :=
    L.convex.addHaar_pos_iff_interior_nonempty.mp
      ((measure_congr hae).symm ▸ K.convex.addHaar_pos_iff_interior_nonempty.mpr hK)
  have hsub : ∀ {A B : ConvexBody E}, (interior (A : Set E)).Nonempty →
      (A : Set E) =ᵐ[volume] (B : Set E) → (A : Set E) ⊆ (B : Set E) := by
    intro A B hAi hAB
    have hint_sub : interior (A : Set E) ⊆ (B : Set E) := fun x hx ↦ by
      by_contra hxB
      have hpos : 0 < volume (interior (A : Set E) ∩ (B : Set E)ᶜ) :=
        (isOpen_interior.inter B.isClosed.isOpen_compl).measure_pos volume ⟨x, hx, hxB⟩
      have hnull : volume (interior (A : Set E) ∩ (B : Set E)ᶜ) = 0 :=
        measure_mono_null (fun _ hy ↦ Or.inl ⟨interior_subset hy.1, hy.2⟩)
          (measure_symmDiff_eq_zero_iff.mpr hAB)
      exact hpos.ne' hnull
    rw [← A.isClosed.closure_eq, ← A.convex.closure_interior_eq_closure_of_nonempty_interior hAi]
    exact closure_minimal hint_sub B.isClosed
  exact ConvexBody.ext (Subset.antisymm (hsub hK hae) (hsub hL_int hae.symm))

end PrivateCompactness

/-! ### Hausdorff continuity of volume, symmetric difference, and moment of inertia -/

section VolumeAndMomentContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_symmDiff_eq (A B : ConvexBody E) :
    volume.real ((A : Set E) ∆ (B : Set E)) =
      volume.real ((A : Set E) \ (B : Set E)) + volume.real ((B : Set E) \ (A : Set E)) := by
  rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff
    (B.isClosed.measurableSet.diff A.isClosed.measurableSet)
    (ne_top_of_le_ne_top A.isCompact.measure_lt_top.ne (measure_mono sdiff_subset))
    (ne_top_of_le_ne_top B.isCompact.measure_lt_top.ne (measure_mono sdiff_subset))]

private lemma exists_volume_real_add_closedBall_lt (K : ConvexBody E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, volume.real ((K : Set E) + Metric.closedBall (0 : E) ε) <
      volume.real (K : Set E) + δ := by
  let S : ℕ → Set E := fun n ↦ (K : Set E) + Metric.closedBall (0 : E) ((n + 1 : ℝ)⁻¹)
  have hS_cpt : ∀ n, IsCompact (S n) := fun n ↦ K.isCompact.add (isCompact_closedBall 0 _)
  have hS_anti : Antitone S := fun _ _ hmn ↦
    Set.add_subset_add Subset.rfl (Metric.closedBall_subset_closedBall (by gcongr))
  have hS_iInter : (⋂ n : ℕ, S n) = (K : Set E) := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ ⟨x, hx, 0, Metric.mem_closedBall_self (by positivity),
      add_zero x⟩⟩
    rw [← K.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, hy, z, hz, hyz⟩ := hx n
    refine ⟨y, hy, ?_⟩
    rw [← hyz, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (by simpa [one_div] using hn)
  have hlim := tendsto_measure_iInter_atTop (s := S)
    (fun n ↦ (hS_cpt n).isClosed.measurableSet.nullMeasurableSet)
    hS_anti ⟨0, (hS_cpt 0).measure_lt_top (μ := volume) |>.ne⟩
  rw [hS_iInter] at hlim
  have hreal := (ENNReal.continuousAt_toReal K.isCompact.measure_lt_top.ne).tendsto.comp hlim
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hreal) δ hδ).exists
  refine ⟨(n + 1 : ℝ)⁻¹, by positivity, ?_⟩
  rw [Real.dist_eq] at hn
  change |(volume (S n)).toReal - (volume (K : Set E)).toReal| < δ at hn
  rw [← measureReal_def, ← measureReal_def] at hn
  linarith [(abs_lt.mp hn).2]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma inner_homothety_subset_of_dist_lt {K L : ConvexBody E} {x₀ : E} {r ε : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall x₀ r ⊆ (K : Set E))
    (hε0 : 0 ≤ ε) (hεr : ε < r) (hdist : dist K L < ε) :
    AffineMap.homothety x₀ (1 - ε / r) '' (K : Set E) ⊆ (L : Set E) := by
  set t : ℝ := 1 - ε / r
  have ht_pos : 0 < t := sub_pos.mpr ((div_lt_one hr).mpr hεr)
  have h1mt : 1 - t = ε / r := by dsimp [t]; ring
  have h_add_sub :
      (AffineMap.homothety x₀ t '' (K : Set E)) + Metric.closedBall (0 : E) ε ⊆
        (L : Set E) + Metric.closedBall (0 : E) ε := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    refine subset_add_closedBall_of_dist_lt hdist ?_
    dsimp only
    rcases hε0.eq_or_lt with rfl | hε_pos
    · have hz0 : z = 0 := by simpa [mem_closedBall_zero_iff] using hz
      simpa [t, hz0, AffineMap.homothety_apply] using hy
    · have hmul : (1 - t) * (r / ε) = 1 := by rw [h1mt]; field_simp [hr.ne', hε_pos.ne']
      have hconv : t • y + (1 - t) • (x₀ + (r / ε) • z) = AffineMap.homothety x₀ t y + z := by
        rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_add, smul_smul, hmul,
          one_smul]
        module
      rw [← hconv]
      have hx₀z : x₀ + (r / ε) • z ∈ (K : Set E) := hball (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hε_pos.le)]
        calc (r / ε) * ‖z‖ ≤ (r / ε) * ε :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (div_nonneg hr.le hε_pos.le)
          _ = r := div_mul_cancel₀ r hε_pos.ne')
      exact K.convex hy hx₀z ht_pos.le
        (sub_nonneg.mpr (by dsimp [t]; linarith [div_nonneg hε0 hr.le])) (add_sub_cancel t 1)
  let A : ConvexBody E := ⟨AffineMap.homothety x₀ t '' (K : Set E),
    K.convex.affine_image _, K.isCompact.image (by fun_prop), K.nonempty.image _⟩
  let B : ConvexBody E := closedBall (0 : E) _ hε0
  exact (add_le_add_iff_right B).mp (by
    change (A + B : Set E) ⊆ (L + B : Set E)
    simpa [A, B, coe_add, coe_closedBall] using h_add_sub)

/-- **Hausdorff continuity of volume radius**: the map `K ↦ K.volumeRadius` is continuous on
`ConvexBody E`. -/
theorem continuous_volumeRadius :
    Continuous (fun K : ConvexBody E ↦ K.volumeRadius) := by
  have hdef : (fun K : ConvexBody E ↦ K.volumeRadius) =
      fun K : ConvexBody E ↦
        (volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1)) ^
          ((Module.finrank ℝ E : ℝ)⁻¹) := funext volumeRadius_def
  rw [hdef]
  exact (continuous_volumeReal.div_const _).rpow_const fun _ ↦ Or.inr (by positivity)

/-- **Hausdorff-to-Nikodým convergence**: if `L a → K` in the Hausdorff metric on `ConvexBody E`,
then `volume.real ((L a : Set E) ∆ (K : Set E)) → 0`. -/
theorem tendsto_volume_real_symmDiff_of_tendsto {α : Type*} {l : Filter α}
    {L : α → ConvexBody E} {K : ConvexBody E} (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun a ↦ volume.real ((L a : Set E) ∆ (K : Set E))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε_pos, hε⟩ := exists_volume_real_add_closedBall_lt K (by positivity : 0 < δ / 4)
  have houter_fin : volume ((K : Set E) + Metric.closedBall (0 : E) ε) ≠ ∞ :=
    (K.isCompact.add (isCompact_closedBall 0 ε)).measure_lt_top.ne
  have hK_sub : (K : Set E) ⊆ (K : Set E) + Metric.closedBall (0 : E) ε :=
    fun x hx ↦ ⟨x, hx, 0, Metric.mem_closedBall_self hε_pos.le, add_zero x⟩
  have houter_diff : volume.real (((K : Set E) + Metric.closedBall (0 : E) ε) \ (K : Set E)) <
      δ / 4 := by
    rw [measureReal_sdiff hK_sub K.isClosed.measurableSet houter_fin]; linarith
  have hvol_lim := continuous_volumeReal.continuousAt.tendsto.comp hL
  filter_upwards [(Metric.tendsto_nhds.mp hL) ε hε_pos,
    (Metric.tendsto_nhds.mp hvol_lim) (δ / 2) (by positivity)] with a ha1 ha2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [Function.comp_def, Real.dist_eq] at ha2
  have hsymm_eq := volume_real_symmDiff_eq (L a) K
  have h1 := measureReal_sdiff_add_inter (μ := volume) (s := (L a : Set E)) (t := (K : Set E))
    K.isClosed.measurableSet (L a).isCompact.measure_lt_top.ne
  have h2 := measureReal_sdiff_add_inter (μ := volume) (s := (K : Set E)) (t := (L a : Set E))
    (L a).isClosed.measurableSet K.isCompact.measure_lt_top.ne
  rw [inter_comm] at h2
  have hLK_sdiff : volume.real ((L a : Set E) \ (K : Set E)) ≤
      volume.real (((K : Set E) + Metric.closedBall (0 : E) ε) \ (K : Set E)) :=
    measureReal_mono (sdiff_subset_sdiff_left (subset_add_closedBall_of_dist_lt ha1))
      (ne_top_of_le_ne_top houter_fin (measure_mono sdiff_subset))
  have habs_le : volume.real (K : Set E) - volume.real (L a : Set E) ≤
      |volume.real (L a : Set E) - volume.real (K : Set E)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

/-- **Hausdorff-to-Nikodým convergence (ENNReal form)**: if `L a → K` in `ConvexBody E`, then
`volume ((L a : Set E) ∆ (K : Set E)) → 0`. -/
theorem tendsto_volume_symmDiff_of_tendsto {α : Type*} {l : Filter α}
    {L : α → ConvexBody E} {K : ConvexBody E} (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun a ↦ volume ((L a : Set E) ∆ (K : Set E))) l (𝓝 0) := by
  have hofReal : Tendsto (fun a ↦ ENNReal.ofReal (volume.real ((L a : Set E) ∆ (K : Set E))))
      l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_volume_real_symmDiff_of_tendsto hL)
  refine hofReal.congr fun a ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (ne_top_of_le_ne_top
    ((L a).isCompact.union K.isCompact).measure_lt_top.ne (measure_mono symmDiff_subset_union))]

/-- Quantitative moment-of-inertia difference bound in terms of symmetric-difference volume:
`|I(K) - I(L)| ≤ max K.circumradius L.circumradius ^ 2 * volume.real (K ∆ L)`. -/
theorem abs_momentOfInertia_sub_le (K L : ConvexBody E) :
    |K.momentOfInertia - L.momentOfInertia| ≤
      max K.circumradius L.circumradius ^ 2 * volume.real ((K : Set E) ∆ (L : Set E)) := by
  set R : ℝ := max K.circumradius L.circumradius
  have hsplit : ∀ A B : ConvexBody E,
      ∫ x in (A : Set E), ‖x‖ ^ 2 =
        (∫ x in (A : Set E) \ (B : Set E), ‖x‖ ^ 2) +
          (∫ x in (A : Set E) ∩ (B : Set E), ‖x‖ ^ 2) := fun A B ↦ by
    have hA : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (A : Set E) volume :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact A.isCompact
    rw [← setIntegral_union disjoint_sdiff_inter
      (A.isClosed.measurableSet.inter B.isClosed.measurableSet)
      (hA.mono_set sdiff_subset) (hA.mono_set inter_subset_left), sdiff_union_inter]
  have hdiff : K.momentOfInertia - L.momentOfInertia =
      (∫ x in (K : Set E) \ (L : Set E), ‖x‖ ^ 2) -
        (∫ x in (L : Set E) \ (K : Set E), ‖x‖ ^ 2) := by
    rw [momentOfInertia_def, momentOfInertia_def, hsplit K L, hsplit L K,
      inter_comm (L : Set E) (K : Set E)]
    ring
  have hbound : ∀ {A B : ConvexBody E}, A.circumradius ≤ R →
      0 ≤ ∫ x in (A : Set E) \ (B : Set E), ‖x‖ ^ 2 ∧
      ∫ x in (A : Set E) \ (B : Set E), ‖x‖ ^ 2 ≤
        R ^ 2 * volume.real ((A : Set E) \ (B : Set E)) := by
    intro A B hAR
    have hnn : 0 ≤ ∫ x in (A : Set E) \ (B : Set E), ‖x‖ ^ 2 :=
      setIntegral_nonneg (A.isClosed.measurableSet.diff B.isClosed.measurableSet)
        fun _ _ ↦ sq_nonneg _
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := (A : Set E) \ (B : Set E)) (f := fun x : E ↦ ‖x‖ ^ 2) (C := R ^ 2)
      ((measure_mono sdiff_subset).trans_lt A.isCompact.measure_lt_top) fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg x) ((A.norm_le_circumradius hx.1).trans hAR) 2
    rw [Real.norm_of_nonneg hnn] at hnorm
    exact ⟨hnn, by linarith⟩
  obtain ⟨h1, hbK⟩ := hbound (A := K) (B := L) (le_max_left _ _)
  obtain ⟨h2, hbL⟩ := hbound (A := L) (B := K) (le_max_right _ _)
  rw [hdiff, volume_real_symmDiff_eq K L, mul_add, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Hausdorff continuity of moment of inertia**: the map `K ↦ K.momentOfInertia` is continuous on
`ConvexBody E`. -/
theorem continuous_momentOfInertia :
    Continuous (fun K : ConvexBody E ↦ K.momentOfInertia) := by
  rw [continuous_iff_continuousAt]
  intro K
  rw [Metric.continuousAt_iff]
  intro δ hδ
  set C : ℝ := (K.circumradius + 1) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  have hsymm_lim := tendsto_volume_real_symmDiff_of_tendsto (l := 𝓝 K) (L := id) tendsto_id
  obtain ⟨ε, hε_pos, hε⟩ := (Metric.tendsto_nhds_nhds.mp hsymm_lim) (δ / C) (div_pos hδ hC_pos)
  refine ⟨min 1 ε, lt_min zero_lt_one hε_pos, fun L hLK ↦ ?_⟩
  have hR_le : max L.circumradius K.circumradius ≤ K.circumradius + 1 :=
    max_le (circumradius_le_of_dist_lt (lt_of_lt_of_le hLK (min_le_left _ _))) (by linarith)
  have hmax_nn : 0 ≤ max L.circumradius K.circumradius :=
    K.circumradius_nonneg.trans (le_max_right _ _)
  have hsymm_lt : volume.real ((L : Set E) ∆ (K : Set E)) < δ / C := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using
      hε (lt_of_lt_of_le hLK (min_le_right _ _))
  rw [Real.dist_eq]
  calc |L.momentOfInertia - K.momentOfInertia|
      ≤ max L.circumradius K.circumradius ^ 2 * volume.real ((L : Set E) ∆ (K : Set E)) :=
        abs_momentOfInertia_sub_le L K
    _ ≤ (K.circumradius + 1) ^ 2 * volume.real ((L : Set E) ∆ (K : Set E)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmax_nn hR_le 2) measureReal_nonneg
    _ ≤ C * volume.real ((L : Set E) ∆ (K : Set E)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) measureReal_nonneg
    _ < C * (δ / C) := mul_lt_mul_of_pos_left hsymm_lt hC_pos
    _ = δ := mul_div_cancel₀ δ hC_pos.ne'

private lemma volume_real_eq_of_tendsto {A : ℕ → ConvexBody E} {K L : ConvexBody E}
    (hlim : Tendsto A atTop (𝓝 L))
    (hvol : ∀ k, volume.real (A k : Set E) = volume.real (K : Set E)) :
    volume.real (L : Set E) = volume.real (K : Set E) := by
  have h := continuous_volumeReal.continuousAt.tendsto.comp hlim
  have hc : ((fun B : ConvexBody E ↦ volume.real (B : Set E)) ∘ A) =
      fun _ ↦ volume.real (K : Set E) := funext hvol
  rw [hc] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end VolumeAndMomentContinuity

/-! ### Joint continuity and Borel measurability of Minkowski and Steiner symmetrization -/

section SymmetrizationContinuityAndMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quantitative joint Hausdorff continuity bound for Minkowski symmetrization on the unit sphere:
`dist (K.minkowskiSymmetral u) (L.minkowskiSymmetral v) ≤ dist K L + 2 * L.circumradius * ‖u - v‖`
for unit vectors `u, v`. -/
theorem dist_minkowskiSymmetral_le {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (K L : ConvexBody E) :
    dist (K.minkowskiSymmetral u) (L.minkowskiSymmetral v) ≤
      dist K L + 2 * L.circumradius * ‖u - v‖ := by
  have hKL_le : ∀ z : E, ‖z‖ ≤ 1 → |K.innerSupportFun z - L.innerSupportFun z| ≤ dist K L := by
    intro z hz
    let g : Metric.closedBall (0 : StrongDual ℝ E) 1 :=
      ⟨InnerProductSpace.toDual ℝ E z, by
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact hz⟩
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist (f := K.radstromEmbedding)
      (g := L.radstromEmbedding) g
    rw [radstromEmbedding_apply, radstromEmbedding_apply, Real.dist_eq,
      (isometry_radstromEmbedding (V := E)).dist_eq] at hcoe
    simpa [g, innerSupportFun_eq_supportFun_toDual] using hcoe
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  set w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hw_norm : ‖w‖ ≤ 1 := by simpa [w] using mem_closedBall_zero_iff.mp hf
  have hf_eq : f = InnerProductSpace.toDual ℝ E w :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
  rw [hf_eq, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_minkowskiSymmetral, innerSupportFun_minkowskiSymmetral]
  set ru := EuclideanGeometry.orthReflection u w
  set rv := EuclideanGeometry.orthReflection v w
  have h1 : |K.innerSupportFun w - L.innerSupportFun w| ≤ dist K L := hKL_le w hw_norm
  have h2 : |K.innerSupportFun ru - L.innerSupportFun ru| ≤ dist K L :=
    hKL_le ru (by rw [LinearIsometryEquiv.norm_map]; exact hw_norm)
  have h3 : |L.innerSupportFun ru - L.innerSupportFun rv| ≤ 4 * L.circumradius * ‖u - v‖ := by
    calc |L.innerSupportFun ru - L.innerSupportFun rv|
        ≤ L.circumradius * ‖ru - rv‖ := L.abs_innerSupportFun_sub_le_circumradius_mul_norm ru rv
      _ ≤ L.circumradius * (4 * ‖u - v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_orthReflection_sub_le hu hv w) L.circumradius_nonneg
      _ ≤ L.circumradius * (4 * ‖u - v‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_norm (by positivity)) L.circumradius_nonneg
      _ = 4 * L.circumradius * ‖u - v‖ := by ring
  have hrew : (K.innerSupportFun w + K.innerSupportFun ru) / 2 -
      (L.innerSupportFun w + L.innerSupportFun rv) / 2 =
      ((K.innerSupportFun w - L.innerSupportFun w) +
        ((K.innerSupportFun ru - L.innerSupportFun ru) +
          (L.innerSupportFun ru - L.innerSupportFun rv))) / 2 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
  linarith

/-- **Joint continuity of Minkowski symmetrization** on `Metric.sphere (0 : E) 1 × ConvexBody E`. -/
theorem continuous_minkowskiSymmetral_sphere :
    Continuous (fun p : Metric.sphere
        (0 : E) 1 × ConvexBody E ↦ p.2.minkowskiSymmetral p.1.val) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, K₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := 2 * K₀.circumradius + 1
  have hM_pos : 0 < M := by have := K₀.circumradius_nonneg; positivity
  refine ⟨min (ε / 2) (ε / (2 * M)), lt_min (half_pos hε) (div_pos hε (by positivity)), ?_⟩
  rintro ⟨u, K⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hu_lt : ‖u.val - u₀.val‖ < ε / (2 * M) := by
    simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hp.1 (min_le_right _ _)
  calc dist (K.minkowskiSymmetral u.val) (K₀.minkowskiSymmetral u₀.val)
      ≤ dist K K₀ + 2 * K₀.circumradius * ‖u.val - u₀.val‖ :=
        dist_minkowskiSymmetral_le (mem_sphere_zero_iff_norm.mp u.property)
          (mem_sphere_zero_iff_norm.mp u₀.property) K K₀
    _ ≤ dist K K₀ + M * ‖u.val - u₀.val‖ := by gcongr; dsimp [M]; linarith
    _ < ε / 2 + M * (ε / (2 * M)) :=
        add_lt_add (lt_of_lt_of_le hp.2 (min_le_left _ _)) (mul_lt_mul_of_pos_left hu_lt hM_pos)
    _ = ε := by field_simp [hM_pos.ne']; ring

section SteinerContinuityAndMeasurability

variable [MeasurableSpace E] [BorelSpace E]

/-- **Joint continuity of Steiner symmetrization at full-dimensional bodies**: if `K₀` has nonempty
interior and `u₀ ∈ Metric.sphere (0 : E) 1`, then `(u, K) ↦ K.steinerSymmetral u.1` is continuous
at `(u₀, K₀)`. -/
theorem continuousAt_steinerSymmetral_of_interior_nonempty
    {u₀ : Metric.sphere (0 : E) 1} {K₀ : ConvexBody E}
    (hK₀ : (interior (K₀ : Set E)).Nonempty) :
    ContinuousAt (fun p : Metric.sphere (0 : E) 1 × ConvexBody E ↦ p.2.steinerSymmetral p.1.val)
      (u₀, K₀) := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro p hp
  have hu : Tendsto (fun n ↦ (p n).1.val) atTop (𝓝 u₀.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hp)
  have hK : Tendsto (fun n ↦ (p n).2) atTop (𝓝 K₀) :=
    continuous_snd.continuousAt.tendsto.comp hp
  have hR_ev : ∀ᶠ n in atTop, ((p n).2.steinerSymmetral (p n).1.val).circumradius ≤
      K₀.circumradius + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hK) 1 zero_lt_one] with n hn
    exact ((p n).2.circumradius_steinerSymmetral_le (p n).1.val).trans
        (circumradius_le_of_dist_lt hn)
  have hsymm_tendsto :
      Tendsto (fun n ↦ volume (((p n).2.steinerSymmetral (p n).1.val : Set E) ∆
        (K₀.steinerSymmetral u₀.val : Set E))) atTop (𝓝 0) := by
    have hT := TauCeti.tendsto_volume_steinerSymmetrization_symmDiff
      (mem_sphere_zero_iff_norm.mp u₀.property) (fun n ↦ mem_sphere_zero_iff_norm.mp
          (p n).1.property)
      hu K₀.isClosed.measurableSet.nullMeasurableSet K₀.isCompact.measure_lt_top.ne
      (fun n ↦ (p n).2.isClosed.measurableSet.nullMeasurableSet)
      (tendsto_volume_symmDiff_of_tendsto hK)
    refine hT.congr fun n ↦ measure_congr ?_
    exact (Set.steinerSymmetral_ae_eq_tauCeti (mem_sphere_zero_iff_norm.mp (p n).1.property)
      (p n).2.isCompact (p n).2.convex).symm.symmDiff
      (Set.steinerSymmetral_ae_eq_tauCeti (mem_sphere_zero_iff_norm.mp u₀.property)
        K₀.isCompact K₀.convex).symm
  have hSK₀_int : (interior (K₀.steinerSymmetral u₀.val : Set E)).Nonempty :=
    interior_nonempty_of_volume_real_eq hK₀ (K₀.volume_steinerSymmetral u₀.val)
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop (hfreq.and_eventually hR_ev)
  obtain ⟨M, φ, hφ_mono, hM_lim⟩ := exists_subseq_tendsto_of_circumradius_le
    (K := fun n ↦ (p (ψ n)).2.steinerSymmetral (p (ψ n)).1.val) (fun n ↦ (hψ n).2)
  have hM_symm : Tendsto (fun _ : ℕ ↦ volume ((M : Set E) ∆ (K₀.steinerSymmetral u₀.val : Set E)))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hsum : Tendsto (fun k ↦
        volume (((p (ψ (φ k))).2.steinerSymmetral (p (ψ (φ k))).1.val : Set E) ∆ (M : Set E)) +
        volume (((p (ψ (φ k))).2.steinerSymmetral (p (ψ (φ k))).1.val : Set E) ∆
          (K₀.steinerSymmetral u₀.val : Set E))) atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [Function.comp_def, add_zero] using (tendsto_volume_symmDiff_of_tendsto hM_lim).add
        (hsymm_tendsto.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hsum
      (fun _ ↦ zero_le) (fun k ↦ ?_)
    rw [symmDiff_comm (M : Set E)]
    exact (measure_symmDiff_le (K₀.steinerSymmetral u₀.val : Set E)
      ((p (ψ (φ k))).2.steinerSymmetral (p (ψ (φ k))).1.val : Set E) (M : Set E)).trans
      (by rw [symmDiff_comm _ (M : Set E), symmDiff_comm (K₀.steinerSymmetral u₀.val : Set E),
        add_comm])
  have hM_eq : M = K₀.steinerSymmetral u₀.val :=
    (eq_of_ae_eq_of_interior_nonempty hSK₀_int (measure_symmDiff_eq_zero_iff.mp
      (tendsto_nhds_unique tendsto_const_nhds hM_symm)).symm).symm
  exact false_of_tendsto_of_ge_dist hε_pos (hM_eq ▸ hM_lim) fun k ↦ (hψ (φ k)).1

/-- Joint continuity of closed convex Steiner symmetrization on the subtype of convex bodies with
nonempty interior. -/
theorem continuous_steinerSymmetral_of_interior_nonempty :
    Continuous (fun p : Metric.sphere (0 : E) 1 ×
        {K : ConvexBody E // (interior (K : Set E)).Nonempty} ↦
      p.2.val.steinerSymmetral p.1.val) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, K₀⟩
  let g : Metric.sphere (0 : E) 1 × {K : ConvexBody E // (interior (K : Set E)).Nonempty} →
      Metric.sphere (0 : E) 1 × ConvexBody E := fun p ↦ (p.1, p.2.val)
  have hg : ContinuousAt g (u₀, K₀) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt
  exact ContinuousAt.comp_of_eq
    (continuousAt_steinerSymmetral_of_interior_nonempty (u₀ := u₀) K₀.property) hg rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_steinerSymmetral_add_closedBall (u : Metric.sphere (0 : E) 1)
    (K : ConvexBody E) :
    Tendsto (fun m : ℕ ↦
        (K + closedBall (0 : E)
          _ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1))).steinerSymmetral u.val)
      atTop (𝓝 (K.steinerSymmetral u.val)) := by
  let r : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hr_nn : ∀ m, 0 ≤ r m := fun m ↦ inv_nonneg.mpr (by positivity)
  let Km : ℕ → ConvexBody E := fun m ↦ K + closedBall (0 : E) _ (hr_nn m)
  let Sm : ℕ → ConvexBody E := fun m ↦ (Km m).steinerSymmetral u.val
  have hu_ne : u.val ≠ 0 := fun h ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp u.property
    simp [h] at h1
  have hS_le : ∀ m, K.steinerSymmetral u.val ≤ Sm m := fun m ↦ steinerSymmetral_mono u.val
    fun x hx ↦ ⟨x, hx, 0, by rw [coe_closedBall]; exact Metric.mem_closedBall_self (hr_nn m),
      add_zero x⟩
  have hKm_anti : ∀ {m n : ℕ}, m ≤ n → Km n ≤ Km m := fun {m n} hmn ↦ by
    change (Km n : Set E) ⊆ (Km m : Set E)
    simpa only [Km, coe_add, coe_closedBall] using
      Set.add_subset_add Subset.rfl (Metric.closedBall_subset_closedBall (by dsimp [r]; gcongr))
  have hS_anti : Antitone (fun m ↦ (Sm m : Set E)) := fun _ _ hmn ↦
    steinerSymmetral_mono u.val (hKm_anti hmn)
  have hS_iInter : (⋂ m : ℕ, (Sm m : Set E)) = (K.steinerSymmetral u.val : Set E) := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun hx ↦ ?_, fun hx m ↦ hS_le m hx⟩
    have hmid : ∀ m : ℕ, ∃ x₁ ∈ Km m, ∃ x₂ ∈ Km m,
        EuclideanGeometry.orthComplProj u.val x₁ = EuclideanGeometry.orthComplProj u.val x₂ ∧
          x = (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u.val x₂) := fun m ↦
      (Set.mem_steinerSymmetral_iff_midpoint hu_ne (Km m).isCompact (Km m).convex).mp (hx m)
    choose x₁ hx₁ x₂ hx₂ hproj hxe using hmid
    have hpair_mem : ∀ m, (x₁ m, x₂ m) ∈ (Km 0 : Set E) ×ˢ (Km 0 : Set E) :=
      fun m ↦ ⟨hKm_anti (Nat.zero_le m) (hx₁ m), hKm_anti (Nat.zero_le m) (hx₂ m)⟩
    obtain ⟨⟨y₁, y₂⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      ((Km 0).isCompact.prod (Km 0).isCompact).tendsto_subseq hpair_mem
    have hmem_K : ∀ (seq : ℕ → E) (y : E), (∀ m, seq m ∈ Km m) →
        Tendsto (fun k ↦ seq (φ k)) atTop (𝓝 y) → y ∈ K := by
      intro seq y hseq hlim
      rw [← SetLike.mem_coe, ← K.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).exists_forall_of_atTop
      set k := max N₁ N₂
      have hφk : N₁ ≤ φ k := (le_max_left N₁ N₂).trans (hφ_mono.id_le k)
      obtain ⟨a, ha, b, hb, hab⟩ := hseq (φ k)
      refine ⟨a, ha, ?_⟩
      rw [coe_closedBall, mem_closedBall_zero_iff] at hb
      have hb_norm : ‖b‖ < ε / 2 := hb.trans_lt
        ((by dsimp [r]; gcongr : r (φ k) ≤ r N₁).trans_lt (by simpa [r, one_div] using hN₁))
      have hdist_seq : dist (seq (φ k)) a = ‖b‖ := by rw [← hab, dist_eq_norm, add_sub_cancel_left]
      calc dist y a ≤ dist y (seq (φ k)) + dist (seq (φ k)) a := dist_triangle _ _ _
        _ = dist (seq (φ k)) y + ‖b‖ := by rw [dist_comm, hdist_seq]
        _ < ε / 2 + ε / 2 := add_lt_add (hN₂ k (le_max_right N₁ N₂)) hb_norm
        _ = ε := add_halves ε
    have hy₁_lim : Tendsto (fun k ↦ x₁ (φ k)) atTop (𝓝 y₁) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hy₂_lim : Tendsto (fun k ↦ x₂ (φ k)) atTop (𝓝 y₂) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hproj_y : EuclideanGeometry.orthComplProj u.val y₁ =
        EuclideanGeometry.orthComplProj u.val y₂ := by
      have hl1 := (EuclideanGeometry.orthComplProj u.val).continuous.continuousAt.tendsto.comp
          hy₁_lim
      have hl2 := (EuclideanGeometry.orthComplProj u.val).continuous.continuousAt.tendsto.comp
          hy₂_lim
      exact tendsto_nhds_unique (hl1.congr fun k ↦ hproj (φ k)) hl2
    have hx_eq : x = (1 / 2 : ℝ) • (y₁ + EuclideanGeometry.orthReflection u.val y₂) := by
      have hcont : Continuous (fun p : E × E ↦
          (1 / 2 : ℝ) • (p.1 + EuclideanGeometry.orthReflection u.val p.2)) := by fun_prop
      have hlim_mid := (hcont.continuousAt.tendsto.comp hφ_lim).congr fun k ↦ (hxe (φ k)).symm
      exact tendsto_nhds_unique tendsto_const_nhds hlim_mid
    exact (Set.mem_steinerSymmetral_iff_midpoint hu_ne K.isCompact K.convex).mpr
      ⟨y₁, hmem_K x₁ y₁ hx₁ hy₁_lim, y₂, hmem_K x₂ y₂ hx₂ hy₂_lim, hproj_y, hx_eq⟩
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hSm_R : ∀ m, (Sm m).circumradius ≤ (Sm 0).circumradius := fun m ↦
    (Sm m).circumradius_le_iff.mpr fun x hx ↦
      (Sm 0).norm_le_circumradius (hS_anti (Nat.zero_le m) hx)
  obtain ⟨M, φ, hφ_mono, hM_lim⟩ :=
    exists_subseq_tendsto_of_circumradius_le (K := Sm ∘ ψ) (fun n ↦ hSm_R (ψ n))
  have hM_le : (M : Set E) ⊆ (K.steinerSymmetral u.val : Set E) := by
    rw [← hS_iInter, subset_iInter_iff]
    intro m
    refine subset_of_tendsto_convexBody hM_lim (Sm m).isClosed ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    exact hS_anti (hk.trans ((hψ_mono.comp hφ_mono).id_le k))
  have hM_eq : M = K.steinerSymmetral u.val :=
    ConvexBody.ext (Subset.antisymm hM_le
      (superset_of_tendsto_convexBody hM_lim fun k ↦ hS_le (ψ (φ k))))
  exact false_of_tendsto_of_ge_dist hε_pos (hM_eq ▸ hM_lim) fun k ↦ hψ (φ k)

/-- **Joint Borel measurability of Steiner symmetrization** on all of
`Metric.sphere (0 : E) 1 × ConvexBody E` (with no interior assumption on `K`). -/
theorem measurable_steinerSymmetral_sphere [MeasurableSpace (ConvexBody E)]
    [BorelSpace (ConvexBody E)] :
    Measurable (fun p : Metric.sphere (0 : E) 1 × ConvexBody E ↦ p.2.steinerSymmetral p.1.val) := by
  let f : ℕ → Metric.sphere (0 : E) 1 × ConvexBody E → ConvexBody E :=
    fun m p ↦ (p.2 + closedBall (0 : E)
      _ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1))).steinerSymmetral p.1.val
  have hf_cont : ∀ m, Continuous (f m) := by
    intro m
    rw [continuous_iff_continuousAt]
    rintro ⟨u₀, K₀⟩
    have hr_nn : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    have hadd_cont : Continuous (fun K : ConvexBody E ↦ K + closedBall (0 : E) _ hr_nn) := by
      rw [Metric.continuous_iff]
      intro K ε hε
      refine ⟨ε, hε, fun L hLK ↦ ?_⟩
      have hiso := isometry_radstromEmbedding (V := E)
      rwa [← hiso.dist_eq, radstromEmbedding_add, radstromEmbedding_add, dist_add_right,
        hiso.dist_eq]
    have hint_pos :
        (interior ((K₀ + closedBall (0 : E) _ hr_nn : ConvexBody E) : Set E)).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := K₀.nonempty
      refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ ((m : ℝ) + 1)⁻¹, fun y hy ↦ ?_,
        isOpen_ball, Metric.mem_ball_self (by positivity)⟩⟩
      exact ⟨x₀, hx₀, y - x₀, by
        rw [coe_closedBall, mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hy).le, add_sub_cancel x₀ y⟩
    let g : Metric.sphere (0 : E) 1 × ConvexBody E → Metric.sphere (0 : E) 1 × ConvexBody E :=
      fun p ↦ (p.1, p.2 + closedBall (0 : E) _ hr_nn)
    have hg : ContinuousAt g (u₀, K₀) :=
      (continuous_fst.prodMk (hadd_cont.comp continuous_snd)).continuousAt
    exact ContinuousAt.comp_of_eq
      (continuousAt_steinerSymmetral_of_interior_nonempty (u₀ := u₀) hint_pos) hg rfl
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦ (hf_cont m).measurable) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨u, K⟩
  exact tendsto_steinerSymmetral_add_closedBall u K

end SteinerContinuityAndMeasurability

end SymmetrizationContinuityAndMeasurability

/-! ### Strict moment-of-inertia drop and single-body dense Steiner rounding -/

section DenseSteinerRounding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strict moment-of-inertia drop lemma**: if `K : ConvexBody E` has nonempty interior and is not
equal to the centered ball `closedBall 0 K.volumeRadius_nonneg` of the same volume, then there
exists a unit direction `u ∈ Metric.sphere (0 : E) 1` such that
`(K.steinerSymmetral u).momentOfInertia < K.momentOfInertia`. -/
theorem exists_momentOfInertia_steinerSymmetral_lt_of_ne_closedBall [Nontrivial E]
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty)
    (hne : K ≠ closedBall (0 : E) _ K.volumeRadius_nonneg) :
    ∃ u ∈ Metric.sphere (0 : E) 1, (K.steinerSymmetral u).momentOfInertia < K.momentOfInertia := by
  by_contra hno
  push Not at hno
  have hfixed : ∀ (e : E) (he : ‖e‖ = 1),
      TauCeti.steinerSymmetrization e he (K : Set E) =ᵐ[volume] (K : Set E) := by
    intro e he
    have heq : (K.steinerSymmetral e).momentOfInertia = K.momentOfInertia :=
      le_antisymm (K.momentOfInertia_steinerSymmetral_le e)
        (hno e (mem_sphere_zero_iff_norm.mpr he))
    rw [momentOfInertia_def, momentOfInertia_def, coe_steinerSymmetral,
      setIntegral_congr_set (Set.steinerSymmetral_ae_eq_tauCeti he K.isCompact K.convex)] at heq
    exact ((TauCeti.integral_norm_sq_steinerSymmetrization_eq_iff e he
      K.isClosed.measurableSet.nullMeasurableSet
      ((continuous_norm.pow 2).continuousOn.integrableOn_compact K.isCompact)).mp heq).symm
  obtain ⟨r, hr0, hK_ball⟩ := TauCeti.exists_ae_eq_ball_of_forall_steinerSymmetrization_ae_eq
    K.isClosed.measurableSet.nullMeasurableSet K.isCompact.measure_lt_top.ne hfixed
  have hball_ae_cb : Metric.ball (0 : E) r =ᵐ[volume] (closedBall (0 : E) _ hr0 : Set E) := by
    rw [coe_closedBall]
    exact ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball])
      measurableSet_ball.nullMeasurableSet Metric.isBounded_closedBall.measure_lt_top.ne
  have hK_eq_cb : K = closedBall (0 : E) _ hr0 :=
    eq_of_ae_eq_of_interior_nonempty hK_int (hK_ball.trans hball_ae_cb)
  have hr_eq : r = K.volumeRadius := by rw [hK_eq_cb, volumeRadius_closedBall]
  exact hne (by rw [hK_eq_cb]; ext x; simp [hr_eq])

/-- **Dense-set strict moment-of-inertia drop**: for any dense subset `T ⊆ Metric.sphere (0 : E) 1`
and any full-dimensional non-ball `K : ConvexBody E`, there exists `u ∈ T` strictly decreasing
`momentOfInertia`. -/
theorem exists_mem_dense_momentOfInertia_steinerSymmetral_lt [Nontrivial E]
    {T : Set (Metric.sphere (0 : E) 1)} (hT : Dense T)
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty)
    (hne : K ≠ closedBall (0 : E) _ K.volumeRadius_nonneg) :
    ∃ u ∈ T, (K.steinerSymmetral u.val).momentOfInertia < K.momentOfInertia := by
  obtain ⟨u₀, hu₀_mem, hlt⟩ :=
    exists_momentOfInertia_steinerSymmetral_lt_of_ne_closedBall hK_int hne
  have hcont_all : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      (K.steinerSymmetral u.val).momentOfInertia) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hg : Continuous (fun w : Metric.sphere (0 : E) 1 ↦ (w, K)) :=
      continuous_id.prodMk continuous_const
    exact continuous_momentOfInertia.continuousAt.comp
      ((continuousAt_steinerSymmetral_of_interior_nonempty (u₀ := u) hK_int).comp
        (f := fun w : Metric.sphere (0 : E) 1 ↦ (w, K)) hg.continuousAt)
  exact hT.exists_mem_open (isOpen_lt hcont_all continuous_const) ⟨⟨u₀, hu₀_mem⟩, hlt⟩

/-- **Bianchi–Klain–Lutwak–Yang–Zhang single-body dense Steiner rounding**: for any dense subset
`T ⊆ Metric.sphere (0 : E) 1`, any convex body `K` with nonempty interior, and any `ε > 0`,
there exist finitely many directions `u 0, …, u (n - 1)` in `T` whose iterated Steiner symmetral
of `K` lies within Hausdorff distance `< ε` of the centered ball of the same volume. -/
theorem exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense [Nontrivial E]
    {T : Set (Metric.sphere (0 : E) 1)} (hT : Dense T)
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : ℕ → E), (∀ k < n, u k ∈ (Subtype.val '' T)) ∧
      dist (K.iteratedSteinerSymmetral u n) (closedBall (0 : E) _ K.volumeRadius_nonneg) < ε := by
  let 𝒪 : Set (ConvexBody E) :=
    {L : ConvexBody E | ∃ (n : ℕ) (u : ℕ → E),
      (∀ k < n, u k ∈ (Subtype.val '' T)) ∧ L = K.iteratedSteinerSymmetral u n}
  have hK_mem : K ∈ 𝒪 := ⟨0, fun _ ↦ 0, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, rfl⟩
  have h𝒪_step : ∀ L ∈ 𝒪, ∀ u ∈ T, L.steinerSymmetral u.val ∈ 𝒪 := by
    rintro L ⟨n, u, hu, rfl⟩ v hv
    refine ⟨n + 1, fun k ↦ if k < n then u k else v.val, fun k _ ↦ ?_, ?_⟩
    · dsimp only
      by_cases hkn : k < n
      · rw [ite_eq_left hkn]; exact hu k hkn
      · rw [ite_eq_right hkn]; exact ⟨v, hv, rfl⟩
    · have hcongr : ∀ m ≤ n,
          K.iteratedSteinerSymmetral (fun k ↦ if k < n then u k else v.val) m =
            K.iteratedSteinerSymmetral u m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          have hmn : m < n := hm
          rw [iteratedSteinerSymmetral_succ, iteratedSteinerSymmetral_succ,
            ih (Nat.le_of_lt hmn), ite_eq_left hmn]
      rw [iteratedSteinerSymmetral_succ, hcongr n le_rfl, ite_eq_right (lt_irrefl n)]
  let m : ℝ := sInf (momentOfInertia '' 𝒪)
  have hm_bdd : BddBelow (momentOfInertia '' 𝒪) :=
    ⟨0, by rintro _ ⟨L, _, rfl⟩; exact L.momentOfInertia_nonneg⟩
  have hseq : ∀ j : ℕ, ∃ L ∈ 𝒪, L.momentOfInertia < m + (j + 1 : ℝ)⁻¹ := fun j ↦ by
    have hne : (momentOfInertia '' 𝒪).Nonempty := ⟨K.momentOfInertia, K, hK_mem, rfl⟩
    obtain ⟨_, ⟨L, hL, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right m (by positivity : (0 : ℝ) < (j + 1 : ℝ)⁻¹))
    exact ⟨L, hL, hy⟩
  choose Lseq hLseq_mem hLseq_lt using hseq
  obtain ⟨Lstar, φ, hφ_mono, hLstar_lim⟩ := exists_subseq_tendsto_of_circumradius_le (K := Lseq)
    (fun j ↦ by
      rcases hLseq_mem j with ⟨n, u, _, hEq⟩
      rw [hEq]; exact K.circumradius_iteratedSteinerSymmetral_le u n)
  have hLstar_vol : volume.real (Lstar : Set E) = volume.real (K : Set E) :=
    volume_real_eq_of_tendsto hLstar_lim fun k ↦ by
      rcases hLseq_mem (φ k) with ⟨n, u, _, hEq⟩
      dsimp only [Function.comp_def]
      rw [hEq]; exact K.volume_iteratedSteinerSymmetral u n
  have hLstar_vr : Lstar.volumeRadius = K.volumeRadius := by
    rw [volumeRadius_def, volumeRadius_def, hLstar_vol]
  have hLstar_int : (interior (Lstar : Set E)).Nonempty :=
    interior_nonempty_of_volume_real_eq hK_int hLstar_vol
  have hLstar_I : Lstar.momentOfInertia = m := by
    have hI_lim := continuous_momentOfInertia.continuousAt.tendsto.comp hLstar_lim
    have htop : Tendsto (fun k : ℕ ↦ m + ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (m + 0)) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop)
    rw [add_zero] at htop
    exact le_antisymm
      (le_of_tendsto_of_tendsto hI_lim htop (Eventually.of_forall fun k ↦ (hLseq_lt (φ k)).le))
      (ge_of_tendsto' hI_lim fun k ↦ csInf_le hm_bdd ⟨Lseq (φ k), hLseq_mem (φ k), rfl⟩)
  have hLstar_ball : Lstar = closedBall (0 : E) _ K.volumeRadius_nonneg := by
    by_contra hne
    have hne' : Lstar ≠ closedBall (0 : E) _ Lstar.volumeRadius_nonneg :=
      fun h ↦ hne (by rw [h]; ext x; simp [hLstar_vr])
    obtain ⟨u, huT, hu_drop⟩ :=
      exists_mem_dense_momentOfInertia_steinerSymmetral_lt hT hLstar_int hne'
    have hg : Continuous (fun A : ConvexBody E ↦ (u, A)) := continuous_const.prodMk continuous_id
    have hS_cont : ContinuousAt (fun A : ConvexBody E ↦ (A.steinerSymmetral u.val).momentOfInertia)
        Lstar :=
      continuous_momentOfInertia.continuousAt.comp
        ((continuousAt_steinerSymmetral_of_interior_nonempty (u₀ := u) hLstar_int).comp
          (f := fun A : ConvexBody E ↦ (u, A)) hg.continuousAt)
    rw [hLstar_I] at hu_drop
    obtain ⟨k, hk⟩ := ((tendsto_order.mp (hS_cont.tendsto.comp hLstar_lim)).2 m hu_drop).exists
    dsimp only [Function.comp_def] at hk
    have hm_le : m ≤ ((Lseq (φ k)).steinerSymmetral u.val).momentOfInertia :=
      csInf_le hm_bdd ⟨_, h𝒪_step _ (hLseq_mem (φ k)) u huT, rfl⟩
    linarith
  rw [hLstar_ball] at hLstar_lim
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hLstar_lim) ε hε).exists
  obtain ⟨n, u, hu, hLk_eq⟩ := hLseq_mem (φ k)
  exact ⟨n, u, hu, hLk_eq ▸ hk⟩

/-- **Symmetric ball-sandwich corollary** (`steiner3.tex` Eq. (8)): if `K` has the same volume as
the unit closed ball and `0 < ε < 1`, then for any dense subset `T ⊆ Metric.sphere (0 : E) 1`,
there exist finitely many directions in `T` whose iterated Steiner symmetral satisfies
`closedBall 0 (1 - ε) ≤ K.iteratedSteinerSymmetral u n ≤ closedBall 0 (1 + ε)`. -/
theorem exists_iteratedSteinerSymmetral_sandwich_of_dense [Nontrivial E]
    {T : Set (Metric.sphere (0 : E) 1)} (hT : Dense T)
    {K : ConvexBody E}
    (hvol : volume.real (K : Set E) = volume.real (Metric.closedBall (0 : E) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n : ℕ) (u : ℕ → E), (∀ k < n, u k ∈ (Subtype.val '' T)) ∧
      closedBall (0 : E) _ (sub_nonneg.mpr hε1.le) ≤ K.iteratedSteinerSymmetral u n ∧
      K.iteratedSteinerSymmetral u n ≤ closedBall (0 : E) _ (by linarith : (0 : ℝ) ≤ 1 + ε) := by
  have hunit_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      Metric.isBounded_closedBall.measure_lt_top.ne
  have hK_int : (interior (K : Set E)).Nonempty :=
    interior_nonempty_of_volume_real_pos (hvol ▸ hunit_pos)
  have hK_vr : K.volumeRadius = 1 := by
    rw [volumeRadius_def, hvol, div_self hunit_pos.ne', Real.one_rpow]
  obtain ⟨n, u, hu, hdist⟩ :=
    exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense hT hK_int hε0
  set L := K.iteratedSteinerSymmetral u n
  have hB_eq : closedBall (0 : E) _ K.volumeRadius_nonneg = closedBall (0 : E) 1 zero_le_one := by
    ext x; simp [hK_vr]
  rw [hB_eq] at hdist
  refine ⟨n, u, hu, ?_, ?_⟩
  · have hhom := inner_homothety_subset_of_dist_lt (K := closedBall (0 : E) 1 zero_le_one) (L := L)
      (x₀ := 0) (r := 1) (ε := ε) zero_lt_one (by rw [coe_closedBall]) hε0.le hε1
      (by rwa [dist_comm])
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 - ε := by simpa [mem_closedBall, dist_zero_right] using hx
    refine hhom ⟨(1 - ε)⁻¹ • x, ?_, ?_⟩
    · rw [coe_closedBall, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hε1.le)),
        inv_mul_le_iff₀ (sub_pos.mpr hε1), mul_one]
      exact hx_norm
    · rw [AffineMap.homothety_apply, div_one, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero,
        smul_inv_smul₀ (sub_pos.mpr hε1).ne']
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := subset_add_closedBall_of_dist_lt hdist hx
    rw [coe_closedBall, mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le y z).trans (add_le_add hy (mem_closedBall_zero_iff.mp hz))

/-- **Deterministic Lyapunov rounding criterion** (Burchard–Fortier single-body convergence bridge):
let `K : ConvexBody E` have nonempty interior and let `u : ℕ → Metric.sphere (0 : E) 1`. Suppose
that for every non-ball `L : ConvexBody E` of the same volume as `K`, every unit direction `v`
with `(L.steinerSymmetral v.1).momentOfInertia < L.momentOfInertia`, and every `δ > 0`, `r > 0`,
if `K.iteratedSteinerSymmetral (fun n ↦ (u n).1) n` enters `Metric.ball L δ` infinitely often,
then there exist arbitrarily large `n` with `K.iteratedSteinerSymmetral (fun n ↦ (u n).1) n ∈
Metric.ball L δ` and `u n ∈ Metric.ball v r`. Then `K.iteratedSteinerSymmetral (fun n ↦ (u n).1) n`
converges in the Hausdorff metric to `closedBall (0 : E) K.volumeRadius_nonneg`. -/
theorem tendsto_iteratedSteinerSymmetral_of_frequently_ball_drop [Nontrivial E]
    {K : ConvexBody E} (hK_int : (interior (K : Set E)).Nonempty)
    {u : ℕ → Metric.sphere (0 : E) 1}
    (hdrop : ∀ (L : ConvexBody E),
      volume.real (L : Set E) = volume.real (K : Set E) →
      L ≠ closedBall (0 : E) _ K.volumeRadius_nonneg →
      ∀ (v : Metric.sphere (0 : E) 1),
        (L.steinerSymmetral v.val).momentOfInertia < L.momentOfInertia →
      ∀ δ > 0, ∀ r > 0,
        (∃ᶠ n in atTop, K.iteratedSteinerSymmetral (fun k ↦ (u k).val) n ∈ Metric.ball L δ) →
        ∃ᶠ n in atTop, K.iteratedSteinerSymmetral (fun k ↦ (u k).val) n ∈ Metric.ball L δ ∧
          u n ∈ Metric.ball v r) :
    Tendsto (fun n ↦ K.iteratedSteinerSymmetral (fun k ↦ (u k).val) n) atTop
      (𝓝 (closedBall (0 : E) _ K.volumeRadius_nonneg)) := by
  let S : ℕ → ConvexBody E := fun n ↦ K.iteratedSteinerSymmetral (fun k ↦ (u k).val) n
  have hI_anti : Antitone (fun n ↦ (S n).momentOfInertia) :=
    antitone_nat_of_succ_le fun n ↦ (S n).momentOfInertia_steinerSymmetral_le (u n).val
  have hI_bdd : BddBelow (Set.range fun n ↦ (S n).momentOfInertia) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (S n).momentOfInertia_nonneg⟩
  set m : ℝ := ⨅ n, (S n).momentOfInertia
  have hI_tendsto : Tendsto (fun n ↦ (S n).momentOfInertia) atTop (𝓝 m) :=
    tendsto_atTop_ciInf hI_anti hI_bdd
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨L, φ, hφ_mono, hL_lim⟩ := exists_subseq_tendsto_of_circumradius_le (K := S ∘ ψ)
    (fun n ↦ K.circumradius_iteratedSteinerSymmetral_le _ _)
  have hL_vol : volume.real (L : Set E) = volume.real (K : Set E) :=
    volume_real_eq_of_tendsto hL_lim fun _ ↦ K.volume_iteratedSteinerSymmetral _ _
  have hL_vr : L.volumeRadius = K.volumeRadius := by rw [volumeRadius_def, volumeRadius_def, hL_vol]
  have hL_int : (interior (L : Set E)).Nonempty := interior_nonempty_of_volume_real_eq hK_int hL_vol
  have hL_ne : L ≠ closedBall (0 : E) _ K.volumeRadius_nonneg := fun hL_eq ↦
    false_of_tendsto_of_ge_dist hε_pos (hL_eq ▸ hL_lim) fun k ↦ hψ (φ k)
  have hL_ne' : L ≠ closedBall (0 : E) _ L.volumeRadius_nonneg :=
    fun h ↦ hL_ne (by rw [h]; ext x; simp [hL_vr])
  obtain ⟨v₀, hv₀_mem, hv₀_lt⟩ :=
    exists_momentOfInertia_steinerSymmetral_lt_of_ne_closedBall hL_int hL_ne'
  let v : Metric.sphere (0 : E) 1 := ⟨v₀, hv₀_mem⟩
  have hL_I : L.momentOfInertia = m := tendsto_nhds_unique
    (continuous_momentOfInertia.continuousAt.tendsto.comp hL_lim)
    (hI_tendsto.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
  have hcont_step : ContinuousAt
      (fun p : Metric.sphere (0 : E) 1 × ConvexBody E ↦
        (p.2.steinerSymmetral p.1.val).momentOfInertia) (v, L) :=
    continuous_momentOfInertia.continuousAt.comp
      (continuousAt_steinerSymmetral_of_interior_nonempty (u₀ := v) hL_int)
  set η : ℝ := (m - (L.steinerSymmetral v.val).momentOfInertia) / 2
  have hη_pos : 0 < η := by
    change 0 < (m - (L.steinerSymmetral v₀).momentOfInertia) / 2
    rw [← hL_I]; exact half_pos (sub_pos.mpr hv₀_lt)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_step η hη_pos
  have hfreq_L : ∃ᶠ n in atTop, S n ∈ Metric.ball L ρ := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hL_lim) ρ hρ_pos).exists_forall_of_atTop
    exact ⟨ψ (φ (max k N)), (le_max_right k N).trans ((hψ_mono.comp hφ_mono).id_le (max k N)),
      hk (max k N) (le_max_left k N)⟩
  obtain ⟨n, hSn_ball, hun_ball⟩ := (hdrop L hL_vol hL_ne v hv₀_lt ρ hρ_pos ρ hρ_pos hfreq_L).exists
  have hclose := hρ (show dist (u n, S n) (v, L) < ρ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hun_ball, Metric.mem_ball.mp hSn_ball⟩)
  rw [Real.dist_eq] at hclose
  have hle := (abs_lt.mp hclose).2
  have hm_le : m ≤ (S (n + 1)).momentOfInertia := ciInf_le hI_bdd (n + 1)
  change m ≤ ((S n).steinerSymmetral (u n).val).momentOfInertia at hm_le
  dsimp [η] at hle
  linarith

end DenseSteinerRounding

end ConvexBody
