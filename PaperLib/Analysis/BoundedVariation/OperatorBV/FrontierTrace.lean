/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.Symbol

import PaperLib.Analysis.BoundedVariation.OperatorBV.ConeRepresentation
import PaperLib.Analysis.BoundedVariation.OperatorBV.StrictDensity
import PaperLib.Analysis.OperatorBV.VariationMeasure
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Boundary Trace Theorem for $\mathbb{C}$-Elliptic $\mathrm{BV}^{\mathbb{A}}$ Spaces

Unconditional proof under standard Lean axioms of the Breit–Diening–Gmeineder boundary trace
theorem for first-order constant-coefficient $\mathbb{C}$-elliptic operators $\mathbb{A}$ on
bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$.

Starting from the pointwise Smith cone representation inequality for smooth functions and the
strict smooth density theorem on bounded Lipschitz domains, we establish:

1. A quantitative boundary-collar $L^1(\partial\Omega)$ estimate for smooth compactly supported
   test functions
   (`PaperLib.OperatorBV.exists_frontierCollarBound_testFunction_of_isCEllipticSymbol`).
2. The existence of a bounded linear trace operator
   $T : \mathrm{BV}^{\mathbb{A}}(\Omega) \to L^1(\partial\Omega, \mathcal{H}^{d-1}; V)$
   agreeing $\mathcal{H}^{d-1}$-a.e. on $\partial\Omega$ with continuous functions on
   $\overline{\Omega}$ and sequentially continuous from strict convergence in
   $\mathrm{BV}^{\mathbb{A}}(\Omega)$ to the $L^1(\partial\Omega)$ norm topology
   (`PaperLib.OperatorBV.exists_frontierTraceCLM_of_isCEllipticSymbol`).

## Main results

* `PaperLib.OperatorBV.exists_frontierCollarBound_testFunction_of_isCEllipticSymbol`
* `PaperLib.OperatorBV.exists_frontierTraceCLM_of_isCEllipticSymbol`

## References

* D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
  $\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559–594, Theorem 1.1 and
  Theorem 4.10.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace PaperLib.OperatorBV

/-! ### 1. Coordinate Geometry and Local Collar Estimates -/

section LocalCollar

private lemma verticalCoord_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (x - y) = verticalCoord x - verticalCoord y := by
  have h := verticalCoord_add (x - y) y; rw [sub_add_cancel] at h; linarith

private lemma tangentialCoord_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by
  have h := tangentialCoord_add (x - y) y; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private lemma tangentialCoord_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (c • x) = c • tangentialCoord x := by ext i; simp [tangentialCoord_apply]

private lemma verticalCoord_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (c • x) = c * verticalCoord x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [verticalCoord_def]
  · simp [verticalCoord_apply_of_pos hd]

private lemma abs_verticalCoord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    |verticalCoord x| ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [verticalCoord_def]
  · have hsq : ‖x‖ ^ 2 = ‖tangentialCoord x‖ ^ 2 + (verticalCoord x) ^ 2 := by
      have hx := norm_sq_euclideanSplitJoin hd (tangentialCoord x) (verticalCoord x)
      rwa [euclideanSplitJoin_tangentialCoord_verticalCoord] at hx
    have hle : |verticalCoord x| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, hsq]; linarith [sq_nonneg ‖tangentialCoord x‖]
    nlinarith [abs_nonneg (verticalCoord x), norm_nonneg x]

private lemma euclideanSplitJoin_sub {d : ℕ} (a b : EuclideanSpace ℝ (Fin (d - 1))) (r s : ℝ) :
    @euclideanSplitJoin d a r - @euclideanSplitJoin d b s =
      @euclideanSplitJoin d (a - b) (r - s) := by
  ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> rfl

private lemma volume_ball_euclidean_eq' {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    :
    volume (ball w r) =
      ENNReal.ofReal (r ^ m) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rw [Measure.addHaar_ball_center volume w r]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have heq : ball (0 : EuclideanSpace ℝ (Fin 0)) r = ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
      ext x; simp [Subsingleton.elim x 0, hr, zero_lt_one]
    rw [pow_zero, ENNReal.ofReal_one, one_mul, heq]
  · have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hm)
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin m)) hr,
      finrank_euclideanSpace_fin]

private lemma lipschitzWith_chartGraph {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    LipschitzWith ⟨1 + M, by positivity⟩
      (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦
        C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  change dist (C.fromCoord (@euclideanSplitJoin d a (C.profile a)))
      (C.fromCoord (@euclideanSplitJoin d b (C.profile b))) ≤ (1 + M) * dist a b
  rw [dist_eq_norm, dist_eq_norm, C.fromCoord_apply, C.fromCoord_apply, add_sub_add_left_eq_sub,
    ← map_sub, C.rotation.symm.norm_map, euclideanSplitJoin_sub]
  have hsq : ‖@euclideanSplitJoin d (a - b) (C.profile a - C.profile b)‖ ^ 2 ≤
      ((1 + M) * ‖a - b‖) ^ 2 := by
    rw [norm_sq_euclideanSplitJoin hd]
    have h1 : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlip a b) 2
    nlinarith [sq_nonneg ‖a - b‖, mul_nonneg hM (sq_nonneg ‖a - b‖)]
  nlinarith [norm_nonneg (@euclideanSplitJoin d (a - b) (C.profile a - C.profile b)),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + M) (norm_nonneg (a - b))]

private lemma lintegral_chartPatch_le {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ball C.center (r₀ / 4) ∩ frontier Ω, f x ∂μHE[d - 1] ≤
      ENNReal.ofReal ((1 + M) ^ (d - 1)) *
        ∫⁻ y' in ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ / 4),
          f (C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))) := by
  let E := EuclideanSpace ℝ (Fin d); let E' := EuclideanSpace ℝ (Fin (d - 1))
  let G : E' → E := fun y' ↦ C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
  let π : E → E' := fun x ↦ tangentialCoord (C.toCoord x)
  let S : Set E := ball C.center (r₀ / 4) ∩ frontier Ω
  let μp : Measure E := (μHE[d - 1] : Measure E).restrict S
  let c : ℝ≥0 := ⟨1 + M, by positivity⟩
  have hGlip : LipschitzWith c G := lipschitzWith_chartGraph hd C hM hlip
  have hπ_cont : Continuous π := by
    have htan : LipschitzWith 1 (tangentialCoord (n := d)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← tangentialCoord_sub, NNReal.coe_one, one_mul]
        exact norm_tangentialCoord_le _
    exact htan.continuous.comp (by
      rw [C.toCoord_def]
      exact C.rotation.continuous.comp (continuous_id.sub continuous_const))
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
  have hGπ : ∀ x ∈ S, G (π x) = x ∧ π x ∈ ball (0 : E') (r₀ / 4) := by
    intro x ⟨hxb, hxfr⟩
    have hmem : x ∈ ball C.center r₀ ∩ frontier Ω := ⟨by rw [mem_ball] at hxb ⊢; linarith, hxfr⟩
    rw [C.inter_ball_frontier_eq hmatch hr₀ hM] at hmem
    refine ⟨by simp only [G, π]; rw [← hmem.2, euclideanSplitJoin_tangentialCoord_verticalCoord,
      C.fromCoord_toCoord], ?_⟩
    rw [mem_ball_zero_iff]
    calc ‖π x‖ ≤ ‖C.toCoord x‖ := norm_tangentialCoord_le _
      _ = dist x C.center := by rw [C.toCoord_apply, C.rotation.norm_map, dist_eq_norm]
      _ < r₀ / 4 := mem_ball.mp hxb
  let K : ℝ≥0∞ := (c : ℝ≥0∞) ^ (d - 1)
  have hK_eq : K = ENNReal.ofReal ((1 + M) ^ (d - 1)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  have hmap_le : μp.map π ≤ K • volume.restrict (ball (0 : E') (r₀ / 4)) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.map_apply hπ_cont.measurable hA]
    simp only [μp, Measure.restrict_apply (hπ_cont.measurable hA), smul_apply, smul_eq_mul,
      Measure.restrict_apply hA]
    calc μHE[d - 1] (π ⁻¹' A ∩ S)
        ≤ μHE[d - 1] (G '' (A ∩ ball (0 : E') (r₀ / 4))) :=
          measure_mono fun x ⟨hxA, hxS⟩ ↦ ⟨π x, ⟨hxA, (hGπ x hxS).2⟩, (hGπ x hxS).1⟩
      _ ≤ K * μHE[d - 1] (A ∩ ball (0 : E') (r₀ / 4)) :=
          hGlip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (d - 1)
      _ = K * volume (A ∩ ball (0 : E') (r₀ / 4)) := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
  have hEq_lint : ∫⁻ x in S, f x ∂μHE[d - 1] = ∫⁻ x, (f ∘ G) (π x) ∂μp := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    simp only [Function.comp_apply, (hGπ x hx).1]
  rw [hEq_lint, ← lintegral_map (hf.comp hGlip.continuous.measurable) hπ_cont.measurable, ← hK_eq]
  exact (lintegral_mono' hmap_le le_rfl).trans_eq (lintegral_smul_measure _ _)

private lemma chartAxis_norm {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d) :
    ‖C.rotation.symm (@euclideanSplitJoin d 0 1)‖ = 1 := by
  have hsq : ‖@euclideanSplitJoin d 0 1‖ ^ 2 = 1 := by rw [norm_sq_euclideanSplitJoin hd]; simp
  simpa using (show ‖@euclideanSplitJoin d 0 1‖ =
    1 by nlinarith [norm_nonneg (@euclideanSplitJoin d 0 1)])

private lemma chartCone_coords {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {M h : ℝ} {y' : EuclideanSpace ℝ (Fin (d - 1))} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ coneSet (C.fromCoord (@euclideanSplitJoin d y' (C.profile y')))
      (C.rotation.symm (@euclideanSplitJoin d 0 1)) h (1 / (4 * (M + 1)))) :
    let α := 1 / (4 * (M + 1))
    let w := C.toCoord z
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖tangentialCoord w - y'‖ < α * (t * h) ∧
      (1 - α) * (t * h) < verticalCoord w - C.profile y' ∧
      verticalCoord w - C.profile y' < (1 + α) * (t * h) := by
  let α : ℝ := 1 / (4 * (M + 1))
  let v : EuclideanSpace ℝ (Fin d) := C.rotation.symm (@euclideanSplitJoin d 0 1)
  let x := C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
  obtain ⟨t, ⟨ht0, ht1⟩, y, hyb, rfl⟩ := mem_coneSet.mp hz
  let q : EuclideanSpace ℝ (Fin d) := C.rotation (y - (x + h • v))
  have hq_norm : ‖q‖ < α * h := by
    have : ‖q‖ = dist y (x + h • v) := by rw [C.rotation.norm_map, dist_eq_norm]
    rw [this]; exact mem_ball.mp hyb
  have hrot_diff : C.toCoord (x + t • (y - x)) - C.toCoord x =
      t • (h • (@euclideanSplitJoin d 0 1) + q) := by
    have hdiff : x + t • (y - x) - x = t • (h • v + C.rotation.symm q) := by
      simp only [q, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_left]
      congr 1; abel
    rw [C.toCoord_apply, C.toCoord_apply, ← map_sub, sub_sub_sub_cancel_right, hdiff,
      map_smul, map_add, map_smul]; simp [v]
  have hx_coord : C.toCoord x = @euclideanSplitJoin d y' (C.profile y') := C.toCoord_fromCoord _
  set w := C.toCoord (x + t • (y - x))
  have hw'_sub : tangentialCoord w - y' = t • tangentialCoord q := by
    have h1 : tangentialCoord (w - C.toCoord x) = tangentialCoord w - y' := by
      rw [tangentialCoord_sub, hx_coord, tangentialCoord_euclideanSplitJoin]
    rw [← h1, hrot_diff, tangentialCoord_smul, tangentialCoord_add, tangentialCoord_smul,
      tangentialCoord_euclideanSplitJoin, smul_zero, zero_add]
  have hwd_sub : verticalCoord w - C.profile y' = t * (h + verticalCoord q) := by
    have h1 : verticalCoord (w - C.toCoord x) = verticalCoord w - C.profile y' := by
      rw [verticalCoord_sub, hx_coord, verticalCoord_euclideanSplitJoin hd]
    rw [← h1, hrot_diff, verticalCoord_smul, verticalCoord_add, verticalCoord_smul,
      verticalCoord_euclideanSplitJoin hd, mul_one]
  have hq_vert : |verticalCoord q| < α * h := (abs_verticalCoord_le_norm q).trans_lt hq_norm
  refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_, ?_⟩
  · rw [hw'_sub, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖tangentialCoord q‖ ≤ t * ‖q‖ :=
          mul_le_mul_of_nonneg_left (norm_tangentialCoord_le q) ht0.le
      _ < t * (α * h) := mul_lt_mul_of_pos_left hq_norm ht0
      _ = α * (t * h) := by ring
  · have hlo : -(α * h) < verticalCoord q := (abs_lt.mp hq_vert).1
    rw [hwd_sub]
    calc (1 - α) * (t * h) = t * (h + -(α * h)) := by ring
      _ < t * (h + verticalCoord q) := mul_lt_mul_of_pos_left (by linarith) ht0
  · have hhi : verticalCoord q < α * h := (abs_lt.mp hq_vert).2
    rw [hwd_sub]
    calc t * (h + verticalCoord q) < t * (h + α * h) := mul_lt_mul_of_pos_left (by linarith) ht0
      _ = (1 + α) * (t * h) := by ring

private lemma chartCone_geometry {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {r₀ M h : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (hh0 : 0 < h) (hh1 : h ≤ r₀ / 8)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hC0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {y' : EuclideanSpace ℝ (Fin (d - 1))}
    (hy' : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (r₀ / 4))
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ coneSet (C.fromCoord (@euclideanSplitJoin d y' (C.profile y')))
      (C.rotation.symm (@euclideanSplitJoin d 0 1)) h (1 / (4 * (M + 1)))) :
    let w := C.toCoord z
    let w' := tangentialCoord w
    let s := verticalCoord w - C.profile w'
    z ∈ Ω ∧ Metric.infDist z (frontier Ω) ≤ 2 * h ∧ 0 < s ∧ y' ∈ ball w' s ∧
      s / 2 ≤ ‖z - C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))‖ := by
  let α : ℝ := 1 / (4 * (M + 1))
  have hα0 : 0 < α := by positivity
  have hMα : (M + 1) * α = 1 / 4 := by dsimp only [α]; field_simp
  have hα_le : α ≤ 1 / 4 := by
    have : 1 ≤ M + 1 := by linarith
    calc α = 1 / (4 * (M + 1)) := rfl
      _ ≤ 1 / (4 * 1) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = 1 / 4 := by ring
  obtain ⟨t, ⟨ht0, ht1⟩, hw'_norm, hwd_lo, hwd_hi⟩ := chartCone_coords hd C hz
  set x := C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
  set w := C.toCoord z
  set w' := tangentialCoord w
  set s := verticalCoord w - C.profile w'
  have hth_pos : 0 < t * h := mul_pos ht0 hh0
  have hth_le : t * h ≤ r₀ / 8 := (mul_le_of_le_one_left hh0.le ht1).trans hh1
  have hprof_diff : |C.profile w' - C.profile y'| ≤ M * (α * (t * h)) :=
    (hlip w' y').trans (mul_le_mul_of_nonneg_left hw'_norm.le hM.le)
  have hprof_lo : -(M * (α * (t * h))) ≤ C.profile w' - C.profile y' := (abs_le.mp hprof_diff).1
  have hprof_hi : C.profile w' - C.profile y' ≤ M * (α * (t * h)) := (abs_le.mp hprof_diff).2
  have hs_lo : (3 / 4) * (t * h) < s := by
    have h1 : (1 - α) * (t * h) - M * (α * (t * h)) = (1 - (M + 1) * α) * (t * h) := by ring
    rw [hMα] at h1; linarith
  have hs_hi : s < (5 / 4) * (t * h) := by
    have h1 : (1 + α) * (t * h) + M * (α * (t * h)) = (1 + (M + 1) * α) * (t * h) := by ring
    rw [hMα] at h1; linarith
  have hs_pos : 0 < s := lt_trans (by positivity) hs_lo
  have hy'_norm : ‖y'‖ < r₀ / 4 := mem_ball_zero_iff.mp hy'
  have hcyl : w ∈ boundaryCylinder d r₀ M := by
    rw [mem_boundaryCylinder]
    refine ⟨?_, ?_⟩
    · have htr : ‖w'‖ ≤ ‖y'‖ + ‖w' - y'‖ := by
        simpa [add_comm] using norm_add_le (w' - y') y'
      have hαth : α * (t * h) ≤ (1 / 4) * (r₀ / 8) :=
        mul_le_mul hα_le hth_le hth_pos.le (by positivity)
      linarith
    · have hpy : |C.profile y'| ≤ M * (r₀ / 4) := by
        have h1 : |C.profile y'| ≤ M * ‖y'‖ := by simpa [hC0] using hlip y' 0
        exact h1.trans (mul_le_mul_of_nonneg_left hy'_norm.le hM.le)
      have hwd_abs : |verticalCoord w| ≤ |C.profile y'| + |verticalCoord w - C.profile y'| := by
        have := abs_add_le (C.profile y') (verticalCoord w - C.profile y')
        simpa [add_sub_cancel] using this
      have hwd_pos : 0 < verticalCoord w - C.profile y' :=
        lt_trans (mul_pos (by linarith) hth_pos) hwd_lo
      have hwd_eq : |verticalCoord w - C.profile y'| = verticalCoord w - C.profile y' :=
        abs_of_pos hwd_pos
      have h1αth : (1 + α) * (t * h) ≤ (5 / 4) * (r₀ / 8) :=
        mul_le_mul (by linarith) hth_le hth_pos.le (by positivity)
      have hMr : 0 < M * r₀ := mul_pos hM hr₀
      linarith
  have hz_mem_Ω : z ∈ Ω := by
    have hw_mem : w ∈ {u | u ∈ boundaryCylinder d r₀ M ∧
        C.profile (tangentialCoord u) < verticalCoord u} := ⟨hcyl, by linarith⟩
    rw [← (C.matchesCylinder_iff.mp hmatch).1, mem_inter_iff, C.mem_image_toCoord,
      C.fromCoord_toCoord] at hw_mem
    exact hw_mem.1
  have hz_infDist : Metric.infDist z (frontier Ω) ≤ 2 * h := by
    have hx_fr : x ∈ frontier Ω :=
      C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hlip hmatch (by linarith)
    have hlt : ‖z - x‖ < (1 + α) * h := norm_sub_lt_of_mem_coneSet (chartAxis_norm hd C) hh0 hz
    have hle : (1 + α) * h ≤ 2 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
    calc Metric.infDist z (frontier Ω) ≤ dist z x := Metric.infDist_le_dist_of_mem hx_fr
      _ = ‖z - x‖ := dist_eq_norm z x
      _ ≤ 2 * h := hlt.le.trans hle
  have hy'_mem_ball : y' ∈ ball w' s := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    have hαth : α * (t * h) ≤ (1 / 4) * (t * h) := mul_le_mul_of_nonneg_right hα_le hth_pos.le
    linarith
  have hnorm_ge : s / 2 ≤ ‖z - x‖ := by
    have h1 : |verticalCoord w - C.profile y'| ≤ ‖w - C.toCoord x‖ := by
      have h2 : verticalCoord (w - C.toCoord x) = verticalCoord w - C.profile y' := by
        rw [verticalCoord_sub, C.toCoord_fromCoord, verticalCoord_euclideanSplitJoin hd]
      rw [← h2]; exact abs_verticalCoord_le_norm _
    have h2 : ‖w - C.toCoord x‖ = ‖z - x‖ := by
      dsimp only [w]
      rw [C.toCoord_apply, C.toCoord_apply, ← map_sub, sub_sub_sub_cancel_right,
        C.rotation.norm_map]
    have h3 : (3 / 4) * (t * h) ≤ (1 - α) * (t * h) :=
      mul_le_mul_of_nonneg_right (by linarith) hth_pos.le
    have h4 : (3 / 4) * (t * h) < |verticalCoord w - C.profile y'| :=
      (h3.trans_lt hwd_lo).trans_le (le_abs_self _)
    linarith
  exact ⟨hz_mem_Ω, hz_infDist, hs_pos, hy'_mem_ball, hnorm_ge⟩

private lemma chartPatch_collarBound {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {r₀ M C₁ C₂ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : BoundaryGraphChart d) (hC0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcone : ∀ (u : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ u →
      ∀ (x v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 → ∀ {h : ℝ}, 0 < h →
        ‖u x‖ₑ ≤
          ENNReal.ofReal (C₁ * h⁻¹ ^ d) *
            (∫⁻ y in ball (x + h • v) (1 / (4 * (M + 1)) * h), ‖u y‖ₑ) +
          ENNReal.ofReal C₂ *
            ∫⁻ z in coneSet x v h (1 / (4 * (M + 1))),
              ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ r₀ / 8)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V)) :
    let α := 1 / (4 * (M + 1))
    let volBall := (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal
    let KM := (1 + M) ^ (d - 1)
    ∫⁻ x in ball C.center (r₀ / 4) ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖(ψ : EuclideanSpace ℝ (Fin d) → V) x‖ₑ ∂μHE[d - 1] ≤
      ENNReal.ofReal (KM * C₁ * α ^ (d - 1) * volBall / h) *
        (∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ‖(ψ : EuclideanSpace ℝ (Fin d) → V) z‖ₑ) +
      ENNReal.ofReal (KM * C₂ * 2 ^ (d - 1) * volBall) *
        (∫⁻ z in {z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
            Metric.infDist z (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ 2 * h},
          ‖firstOrderApply A (ψ : EuclideanSpace ℝ (Fin d) → V) z‖ₑ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let α : ℝ := 1 / (4 * (M + 1))
  have hα0 : 0 < α := by positivity
  let volBall : ℝ := (volume (ball (0 : E') 1)).toReal
  have hvol_nn : 0 ≤ volBall := ENNReal.toReal_nonneg
  have hvol_eq : ENNReal.ofReal volBall = volume (ball (0 : E') 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let KM : ℝ := (1 + M) ^ (d - 1)
  let G : E' → E := fun y' ↦ C.fromCoord (@euclideanSplitJoin d y' (C.profile y'))
  have hG_cont : Continuous G := (lipschitzWith_chartGraph hd C hM.le hlip).continuous
  let v : E := C.rotation.symm (@euclideanSplitJoin d 0 1)
  have hv_norm : ‖v‖ = 1 := chartAxis_norm hd C
  have hstep1 :
      ∫⁻ x in ball C.center (r₀ / 4) ∩ frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1] ≤
        ENNReal.ofReal KM * ∫⁻ y' in ball (0 : E') (r₀ / 4), ‖(ψ : E → V) (G y')‖ₑ :=
    lintegral_chartPatch_le hd C hr₀ hM.le hlip hmatch ψ.continuous.eNorm.measurable
  -- Tonelli bound on the ball term
  let Bset : Set (E' × E) := {p | p.1 ∈ ball (0 : E') (r₀ / 4) ∧ p.2 ∈ ball (G p.1 + h • v) (α * h)}
  have hBopen : IsOpen Bset :=
    (isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist ((hG_cont.comp continuous_fst).add continuous_const))
        continuous_const)
  have hBmeas : Measurable (fun p : E' × E ↦ Bset.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) p) :=
    (ψ.continuous.eNorm.measurable.comp measurable_snd).indicator hBopen.measurableSet
  have hball_tonelli :
      ∫⁻ y' in ball (0 : E') (r₀ / 4), ∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E → V) z‖ₑ ≤
        ENNReal.ofReal ((α * h) ^ (d - 1) * volBall) * ∫⁻ z in (Ω : Set E), ‖(ψ : E → V) z‖ₑ := by
    have hrew : ∫⁻ y' in ball (0 : E') (r₀ / 4),
          ∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E → V) z‖ₑ =
        ∫⁻ y', ∫⁻ z, Bset.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) (y', z) := by
      rw [← lintegral_indicator isOpen_ball.measurableSet]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy' : y' ∈ ball (0 : E') (r₀ / 4)
      · rw [indicator_of_mem hy', ← lintegral_indicator isOpen_ball.measurableSet]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ ball (G y' + h • v) (α * h)
        · rw [indicator_of_mem hz, indicator_of_mem (show (y', z) ∈ Bset from ⟨hy', hz⟩)]
        · rw [indicator_of_notMem hz,
            indicator_of_notMem (show (y', z) ∉ Bset from fun hp ↦ hz hp.2)]
      · rw [indicator_of_notMem hy']
        simp [fun z : E ↦ indicator_of_notMem (show (y', z) ∉ Bset from fun hp ↦ hy' hp.1)
          (fun q ↦ ‖(ψ : E → V) q.2‖ₑ)]
    rw [hrew, lintegral_lintegral_swap hBmeas.aemeasurable,
      ← lintegral_indicator Ω.isOpen.measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    by_cases hzΩ : z ∈ (Ω : Set E)
    · rw [indicator_of_mem hzΩ]
      let w' : E' := tangentialCoord (C.toCoord z)
      have hinner_le : ∀ y' : E', Bset.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) (y', z) ≤
            (ball w' (α * h)).indicator (fun _ ↦ ‖(ψ : E → V) z‖ₑ) y' := by
        intro y'
        by_cases hp : (y', z) ∈ Bset
        · rcases hp with ⟨hy', hzb⟩
          have hc : z ∈ coneSet (G y') v h α :=
            mem_coneSet.mpr ⟨1, ⟨zero_lt_one, le_rfl⟩, z, hzb, by simp⟩
          obtain ⟨t, ⟨_, ht1⟩, hnorm, _, _⟩ := chartCone_coords hd C hc
          have hy'w : y' ∈ ball w' (α * h) := by
            rw [mem_ball, dist_comm, dist_eq_norm]
            exact hnorm.trans_le
              (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hh0.le ht1) hα0.le)
          rw [indicator_of_mem (show (y', z) ∈ Bset from ⟨hy', hzb⟩), indicator_of_mem hy'w]
        · rw [indicator_of_notMem hp]; exact bot_le
      calc ∫⁻ y', Bset.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) (y', z)
          ≤ ∫⁻ y', (ball w' (α * h)).indicator (fun _ ↦ ‖(ψ : E → V) z‖ₑ) y' :=
            lintegral_mono hinner_le
        _ = ENNReal.ofReal ((α * h) ^ (d - 1) * volBall) * ‖(ψ : E → V) z‖ₑ := by
            rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const,
              volume_ball_euclidean_eq' w' (mul_pos hα0 hh0), ← hvol_eq,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
    · rw [indicator_of_notMem hzΩ, mul_zero]
      have hzero : ∀ y' : E', Bset.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) (y', z) = 0 := by
        intro y'; refine indicator_of_notMem ?_ _; rintro ⟨hy', hzb⟩
        have hc : z ∈ coneSet (G y') v h α :=
          mem_coneSet.mpr ⟨1, ⟨zero_lt_one, le_rfl⟩, z, hzb, by simp⟩
        exact hzΩ (chartCone_geometry hd C hr₀ hM hh0 hh1 hC0 hlip hmatch hy' hc).1
      simp [hzero]
  let Kset : Set (E' × E) := {p | p.1 ∈ ball (0 : E') (r₀ / 4) ∧ p.2 ∈ coneSet (G p.1) v h α}
  have hKopen : IsOpen Kset := by
    have heq : Kset = ⋃ t ∈ Set.Ioc (0 : ℝ) 1,
        (Prod.fst ⁻¹' ball (0 : E') (r₀ / 4)) ∩
          {p : E' × E | dist p.2 (G p.1 + (t * h) • v) < t * α * h} := by
      ext ⟨y', z⟩
      simp only [Kset, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_ball,
        coneSet_eq_biUnion_ball]
      exact ⟨fun ⟨hy', t, ht, hzb⟩ ↦ ⟨t, ht, hy', hzb⟩, fun ⟨t, ht, hy', hzb⟩ ↦ ⟨hy', t, ht, hzb⟩⟩
    rw [heq]
    refine isOpen_biUnion fun t _ ↦ (isOpen_ball.preimage continuous_fst).inter ?_
    exact isOpen_lt (continuous_snd.dist ((hG_cont.comp continuous_fst).add continuous_const))
      continuous_const
  let Fcone : E' × E → ℝ≥0∞ :=
    fun p ↦ ‖firstOrderApply A (ψ : E → V) p.2‖ₑ * (‖p.2 - G p.1‖ₑ ^ (d - 1))⁻¹
  have hFcone_meas : Measurable Fcone :=
    ((contDiff_firstOrderApply A ψ.contDiff).continuous.eNorm.measurable.comp measurable_snd).mul
      (((continuous_snd.sub (hG_cont.comp continuous_fst)).eNorm.measurable.pow_const (d - 1)).inv)
  have hKmeas : Measurable (fun p : E' × E ↦ Kset.indicator Fcone p) :=
    hFcone_meas.indicator hKopen.measurableSet
  let collarSet : Set E :=
    {z ∈ (Ω : Set E) | Metric.infDist z (frontier (Ω : Set E)) ≤ 2 * h}
  have hcollar_meas : MeasurableSet collarSet :=
    Ω.isOpen.measurableSet.inter
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hcone_tonelli :
      ∫⁻ y' in ball (0 : E') (r₀ / 4),
          ∫⁻ z in coneSet (G y') v h α,
            ‖firstOrderApply A (ψ : E → V) z‖ₑ * (‖z - G y'‖ₑ ^ (d - 1))⁻¹ ≤
        ENNReal.ofReal (2 ^ (d - 1) * volBall) *
          ∫⁻ z in collarSet, ‖firstOrderApply A (ψ : E → V) z‖ₑ := by
    have hrew : ∫⁻ y' in ball (0 : E') (r₀ / 4),
          ∫⁻ z in coneSet (G y') v h α,
            ‖firstOrderApply A (ψ : E → V) z‖ₑ * (‖z - G y'‖ₑ ^ (d - 1))⁻¹ =
        ∫⁻ y', ∫⁻ z, Kset.indicator Fcone (y', z) := by
      rw [← lintegral_indicator isOpen_ball.measurableSet]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy' : y' ∈ ball (0 : E') (r₀ / 4)
      · rw [indicator_of_mem hy', ← lintegral_indicator (measurableSet_coneSet (G y') v h α)]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ coneSet (G y') v h α
        · rw [indicator_of_mem hz, indicator_of_mem (show (y', z) ∈ Kset from ⟨hy', hz⟩)]
        · rw [indicator_of_notMem hz,
            indicator_of_notMem (show (y', z) ∉ Kset from fun hp ↦ hz hp.2)]
      · rw [indicator_of_notMem hy']
        simp [fun z : E ↦ indicator_of_notMem (show (y', z) ∉ Kset from fun hp ↦ hy' hp.1) Fcone]
    rw [hrew, lintegral_lintegral_swap hKmeas.aemeasurable, ← lintegral_indicator hcollar_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    let w := C.toCoord z; let w' := tangentialCoord w; let s := verticalCoord w - C.profile w'
    by_cases hzs : z ∈ collarSet ∧ 0 < s
    · rw [indicator_of_mem hzs.1]
      have hs0 : 0 < s := hzs.2
      have hinner_le : ∀ y' : E', Kset.indicator Fcone (y', z) ≤
            (ball w' s).indicator
              (fun _ ↦ ‖firstOrderApply A (ψ : E → V) z‖ₑ *
                (ENNReal.ofReal (s / 2) ^ (d - 1))⁻¹) y' := by
        intro y'
        by_cases hp : (y', z) ∈ Kset
        · rcases hp with ⟨hy', hzc⟩
          obtain ⟨_, _, _, hy'b, hnorm⟩ :=
            chartCone_geometry hd C hr₀ hM hh0 hh1 hC0 hlip hmatch hy' hzc
          rw [indicator_of_mem (show (y', z) ∈ Kset from ⟨hy', hzc⟩), indicator_of_mem hy'b]
          refine mul_le_mul_right (ENNReal.inv_le_inv.mpr (pow_le_pow_left ?_ (d - 1))) _
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
        · rw [indicator_of_notMem hp]; exact bot_le
      have hker_vol : (ENNReal.ofReal (s / 2) ^ (d - 1))⁻¹ * volume (ball w' s) =
            ENNReal.ofReal (2 ^ (d - 1) * volBall) := by
        rw [volume_ball_euclidean_eq' w' hs0, ← hvol_eq, ← mul_assoc,
          ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : ENNReal.ofReal ((s / 2) ^ (d - 1)) =
            ENNReal.ofReal (s ^ (d - 1)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (d - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_eq_mul_inv]
        have hs_ne0 : ENNReal.ofReal (s ^ (d - 1)) ≠ 0 := by simp [pow_pos hs0]
        rw [h1, ENNReal.mul_inv (Or.inl hs_ne0) (Or.inl ENNReal.ofReal_ne_top),
          mul_comm (ENNReal.ofReal (s ^ (d - 1)))⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel hs_ne0 ENNReal.ofReal_ne_top, mul_one,
          ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow, inv_inv]
      calc ∫⁻ y', Kset.indicator Fcone (y', z)
          ≤ ∫⁻ y', (ball w' s).indicator (fun _ ↦ ‖firstOrderApply A (ψ : E → V) z‖ₑ *
              (ENNReal.ofReal (s / 2) ^ (d - 1))⁻¹) y' := lintegral_mono hinner_le
        _ = ENNReal.ofReal (2 ^ (d - 1) * volBall) * ‖firstOrderApply A (ψ : E → V) z‖ₑ := by
            rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const,
              mul_assoc, hker_vol, mul_comm]
    · have hzero : ∀ y' : E', Kset.indicator Fcone (y', z) = 0 := by
        intro y'; refine indicator_of_notMem ?_ _; rintro ⟨hy', hzc⟩
        obtain ⟨hzΩ, hzinf, hspos, _, _⟩ :=
          chartCone_geometry hd C hr₀ hM hh0 hh1 hC0 hlip hmatch hy' hzc
        exact hzs ⟨⟨hzΩ, hzinf⟩, hspos⟩
      simp [hzero]
  have hpow_h : KM * (C₁ * h⁻¹ ^ d * ((α * h) ^ (d - 1) * volBall)) =
      KM * C₁ * α ^ (d - 1) * volBall / h := by
    have hd_eq : h ^ d = h ^ (d - 1) * h := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [mul_pow, inv_pow, hd_eq]
    have hhne : h ≠ 0 := hh0.ne'; have hpow_ne : h ^ (d - 1) ≠ 0 := pow_ne_zero _ hhne
    field_simp
  have hBmeas2 : Measurable (fun y' : E' ↦
      ∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E → V) z‖ₑ) := by
    let B2 : Set (E' × E) := {p | p.2 ∈ ball (G p.1 + h • v) (α * h)}
    have hm : Measurable (fun p : E' × E ↦ B2.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) p) :=
      (ψ.continuous.eNorm.measurable.comp measurable_snd).indicator
        (isOpen_lt (continuous_snd.dist ((hG_cont.comp continuous_fst).add continuous_const))
          continuous_const).measurableSet
    have hEq : (fun y' : E' ↦ ∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E → V) z‖ₑ) =
        fun y' ↦ ∫⁻ z, B2.indicator (fun q ↦ ‖(ψ : E → V) q.2‖ₑ) (y', z) := by
      ext y'; rw [← lintegral_indicator isOpen_ball.measurableSet]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ ball (G y' + h • v) (α * h)
      · rw [indicator_of_mem hz, indicator_of_mem (show (y', z) ∈ B2 from hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show (y', z) ∉ B2 from hz)]
    rw [hEq]; exact hm.lintegral_prod_right'
  have hc1 : ENNReal.ofReal KM *
        (ENNReal.ofReal (C₁ * h⁻¹ ^ d) * ENNReal.ofReal ((α * h) ^ (d - 1) * volBall)) =
      ENNReal.ofReal (KM * C₁ * α ^ (d - 1) * volBall / h) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow_h]
  have hc2 : ENNReal.ofReal KM *
        (ENNReal.ofReal C₂ * ENNReal.ofReal (2 ^ (d - 1) * volBall)) =
      ENNReal.ofReal (KM * C₂ * 2 ^ (d - 1) * volBall) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ x in ball C.center (r₀ / 4) ∩ frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1]
      ≤ ENNReal.ofReal KM * ∫⁻ y' in ball (0 : E') (r₀ / 4), ‖(ψ : E → V) (G y')‖ₑ := hstep1
    _ ≤ ENNReal.ofReal KM *
          (∫⁻ y' in ball (0 : E') (r₀ / 4),
            ENNReal.ofReal (C₁ * h⁻¹ ^ d) * (∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E →
              V) z‖ₑ) +
            ENNReal.ofReal C₂ *
              ∫⁻ z in coneSet (G y') v h α,
                ‖firstOrderApply A (ψ : E → V) z‖ₑ * (‖z - G y'‖ₑ ^ (d - 1))⁻¹) := by
        gcongr with y'; exact hcone ψ ψ.contDiff (G y') v hv_norm hh0
    _ = ENNReal.ofReal KM *
          (ENNReal.ofReal (C₁ * h⁻¹ ^ d) *
              (∫⁻ y' in ball (0 : E') (r₀ / 4),
                ∫⁻ z in ball (G y' + h • v) (α * h), ‖(ψ : E → V) z‖ₑ) +
            ENNReal.ofReal C₂ *
              ∫⁻ y' in ball (0 : E') (r₀ / 4),
                ∫⁻ z in coneSet (G y') v h α,
                  ‖firstOrderApply A (ψ : E → V) z‖ₑ * (‖z - G y'‖ₑ ^ (d - 1))⁻¹) := by
        congr 1
        rw [lintegral_add_left' (hBmeas2.aemeasurable.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal KM *
          (ENNReal.ofReal (C₁ * h⁻¹ ^ d) *
              (ENNReal.ofReal ((α * h) ^ (d - 1) * volBall) * ∫⁻ z in (Ω : Set E), ‖(ψ : E →
                V) z‖ₑ) +
            ENNReal.ofReal C₂ *
              (ENNReal.ofReal (2 ^ (d - 1) * volBall) *
                ∫⁻ z in collarSet, ‖firstOrderApply A (ψ : E → V) z‖ₑ)) := by gcongr
    _ = ENNReal.ofReal (KM * C₁ * α ^ (d - 1) * volBall / h) * (∫⁻ z in (Ω : Set E), ‖(ψ : E →
      V) z‖ₑ) +
        ENNReal.ofReal (KM * C₂ * 2 ^ (d - 1) * volBall) *
          (∫⁻ z in collarSet, ‖firstOrderApply A (ψ : E → V) z‖ₑ) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        congr 1
        · rw [mul_assoc (ENNReal.ofReal KM), hc1]
        · rw [mul_assoc (ENNReal.ofReal KM), hc2]

end LocalCollar

/-! ### 2. Global Boundary Collar Estimate for Test Functions -/

section GlobalCollar

private lemma lintegral_finset_biUnion_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Finset ι) (A : ι → Set X) :
    ∫⁻ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)

/-- **Quantitative boundary-collar trace estimate for smooth test functions.**
For any $\mathbb{C}$-elliptic constant-coefficient homogeneous first-order symbol `A` and any
bounded Lipschitz domain `Ω ⊆ ℝ^d`, there exist constants `C > 0` and `h₀ > 0` such that for every
`h ∈ (0, h₀]` and every smooth compactly supported test function `ψ : 𝓓(⊤, V)`, the
`L¹(∂Ω, μHE[d - 1])` norm of `ψ` is bounded by `(C / h)` times its `L¹(Ω)` norm plus `C` times the
`L¹` integral of `firstOrderApply A ψ` over the boundary collar
`{z ∈ Ω | Metric.infDist z (frontier Ω) ≤ 2 * h}`. -/
theorem exists_frontierCollarBound_testFunction_of_isCEllipticSymbol {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (C h₀ : ℝ), 0 < C ∧ 0 < h₀ ∧
      ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
        ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
          ∫⁻ x, ‖(ψ : EuclideanSpace ℝ (Fin d) → V) x‖ₑ ∂
              ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) ≤
            ENNReal.ofReal (C / h) *
              (∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                ‖(ψ : EuclideanSpace ℝ (Fin d) → V) z‖ₑ) +
            ENNReal.ofReal C *
              (∫⁻ z in {z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
                  Metric.infDist z (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ 2 * h},
                ‖firstOrderApply A (ψ : EuclideanSpace ℝ (Fin d) → V) z‖ₑ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  rcases (frontier (Ω : Set E)).eq_empty_or_nonempty with hfr | _
  · refine ⟨1, 1, one_pos, one_pos, fun _ _ ↦ ?_⟩; simp [hfr]
  obtain ⟨hbdd, r₀, M, hLip⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨hd, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp hLip
  let α : ℝ := 1 / (4 * (M + 1))
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hcone⟩ :=
    eNorm_le_coneRepresentation_of_isCEllipticSymbol hd hA hα0 hα1
  have hKcomp : IsCompact (frontier (Ω : Set E)) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨t, ht_sub, ht_cov⟩ := hKcomp.elim_nhds_subcover (fun z ↦ ball z (r₀ / 4))
    (fun z _ ↦ ball_mem_nhds z (by positivity))
  let volBall : ℝ := (volume (ball (0 : E') 1)).toReal
  have hvol_nn : 0 ≤ volBall := ENNReal.toReal_nonneg
  let KM : ℝ := (1 + M) ^ (d - 1)
  let K₁ : ℝ := KM * C₁ * α ^ (d - 1) * volBall
  let K₂ : ℝ := KM * C₂ * 2 ^ (d - 1) * volBall
  let C_glob : ℝ := max 1 ((t.card : ℝ) * max K₁ K₂)
  refine ⟨C_glob, r₀ / 8, lt_of_lt_of_le one_pos (le_max_left _ _), by positivity,
    fun {h} ⟨hh0, hh1⟩ ψ ↦ ?_⟩
  let collarSet : Set E := {z ∈ (Ω : Set E) | Metric.infDist z (frontier (Ω : Set E)) ≤ 2 * h}
  have hcov_inter :
      frontier (Ω : Set E) ⊆ ⋃ z ∈ t, (ball z (r₀ / 4) ∩ frontier (Ω : Set E)) := by
    intro x hx; obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion₂.mpr ⟨z, hzt, hxz, hx⟩
  classical
  have hsum_le :
      ∫⁻ x in frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1] ≤
        ∑ z ∈ t, ∫⁻ x in ball z (r₀ / 4) ∩ frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1] :=
    (lintegral_mono_set hcov_inter).trans (lintegral_finset_biUnion_le _ _ _ _)
  have hterm : ∀ z ∈ t,
      ∫⁻ x in ball z (r₀ / 4) ∩ frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1] ≤
        ENNReal.ofReal (K₁ / h) * (∫⁻ y in (Ω : Set E), ‖(ψ : E → V) y‖ₑ) +
        ENNReal.ofReal K₂ * (∫⁻ y in collarSet, ‖firstOrderApply A (ψ : E → V) y‖ₑ) := by
    intro z hzt
    obtain ⟨C, hcent, hC0, hlip, hmatch⟩ := hcharts z (ht_sub z hzt)
    rw [← hcent]
    exact chartPatch_collarBound hd hr₀ hM hC₁ hC₂ C hC0 hlip hmatch hcone hh0 hh1 ψ
  have hK₁_le : (t.card : ℝ) * (K₁ / h) ≤ C_glob / h := by
    have h1 : (t.card : ℝ) * K₁ ≤ C_glob :=
      (mul_le_mul_of_nonneg_left (le_max_left K₁ K₂) (Nat.cast_nonneg _)).trans (le_max_right _ _)
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hh0.le
  have hK₂_le : (t.card : ℝ) * K₂ ≤ C_glob :=
    (mul_le_mul_of_nonneg_left (le_max_right K₁ K₂) (Nat.cast_nonneg _)).trans (le_max_right _ _)
  calc ∫⁻ x in frontier (Ω : Set E), ‖(ψ : E → V) x‖ₑ ∂μHE[d - 1]
      ≤ ∑ z ∈ t, (ENNReal.ofReal (K₁ / h) * (∫⁻ y in (Ω : Set E), ‖(ψ : E → V) y‖ₑ) +
          ENNReal.ofReal K₂ * (∫⁻ y in collarSet, ‖firstOrderApply A (ψ : E → V) y‖ₑ)) :=
        hsum_le.trans (Finset.sum_le_sum hterm)
    _ = ENNReal.ofReal ((t.card : ℝ) * (K₁ / h)) * (∫⁻ y in (Ω : Set E), ‖(ψ : E → V) y‖ₑ) +
        ENNReal.ofReal ((t.card : ℝ) * K₂) *
          (∫⁻ y in collarSet, ‖firstOrderApply A (ψ : E → V) y‖ₑ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          ← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C_glob / h) * (∫⁻ y in (Ω : Set E), ‖(ψ : E → V) y‖ₑ) +
        ENNReal.ofReal C_glob * (∫⁻ y in collarSet, ‖firstOrderApply A (ψ : E → V) y‖ₑ) := by gcongr

end GlobalCollar

/-! ### 3. Construction of the Bounded Linear Trace Operator -/

section TraceConstruction

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private def collarOpen (Ω : Opens (Euc d)) (h : ℝ) : Opens (Euc d) :=
  ⟨{z ∈ (Ω : Set (Euc d)) | 2 * h < Metric.infDist z (frontier (Ω : Set (Euc d)))},
    Ω.isOpen.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))⟩

private lemma collarOpen_le (Ω : Opens (Euc d)) (h : ℝ) : collarOpen Ω h ≤ Ω := fun _ hz ↦ hz.1

private lemma diff_collarOpen_eq (Ω : Opens (Euc d)) (h : ℝ) :
    (Ω : Set (Euc d)) \ (collarOpen Ω h : Set (Euc d)) =
      {z ∈ (Ω : Set (Euc d)) | Metric.infDist z (frontier (Ω : Set (Euc d))) ≤ 2 * h} := by
  ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, collarOpen]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_not_gt fun hlt ↦ h2 ⟨h1, hlt⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun hc ↦ not_lt.mpr h2 hc.2⟩⟩

private def collarVar (A : Euc d →L[ℝ] (V →L[ℝ] W)) (Ω : Opens (Euc d)) (h : ℝ)
    (u : Euc d → V) : ℝ :=
  (aTotalVariationOn A volume Ω u).toReal - (aTotalVariationOn A volume (collarOpen Ω h) u).toReal

private lemma memLp_testFunction_sigma {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (ψ : 𝓓((⊤ : Opens (Euc d)), V)) : MemLp (ψ : Euc d → V) 1 σ := by
  obtain ⟨B, hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  exact MemLp.of_bound ψ.continuous.aestronglyMeasurable B (ae_of_all _ hB)

private def testToLpSigma {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (ψ : 𝓓((⊤ : Opens (Euc d)), V)) : Lp V 1 σ :=
  (memLp_testFunction_sigma ψ).toLp (ψ : Euc d → V)

private lemma norm_testToLpSigma {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (ψ : 𝓓((⊤ : Opens (Euc d)), V)) :
    ‖testToLpSigma (σ := σ) ψ‖ = (∫⁻ x, ‖(ψ : Euc d → V) x‖ₑ ∂σ).toReal := by
  rw [testToLpSigma, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable]

private lemma testToLpSigma_add {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (ψ φ : 𝓓((⊤ : Opens (Euc d)), V)) :
    testToLpSigma (σ := σ) (ψ + φ) = testToLpSigma (σ := σ) ψ + testToLpSigma (σ := σ) φ := by
  ext1; filter_upwards [(memLp_testFunction_sigma (σ := σ) (ψ + φ)).coeFn_toLp,
    (memLp_testFunction_sigma (σ := σ) ψ).coeFn_toLp,
    (memLp_testFunction_sigma (σ := σ) φ).coeFn_toLp,
    Lp.coeFn_add (testToLpSigma (σ := σ) ψ) (testToLpSigma (σ := σ) φ)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply]; simp only [testToLpSigma, h1, h2, h3]; rfl

private lemma testToLpSigma_sub {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (ψ φ : 𝓓((⊤ : Opens (Euc d)), V)) :
    testToLpSigma (σ := σ) (ψ - φ) = testToLpSigma (σ := σ) ψ - testToLpSigma (σ := σ) φ := by
  ext1; filter_upwards [(memLp_testFunction_sigma (σ := σ) (ψ - φ)).coeFn_toLp,
    (memLp_testFunction_sigma (σ := σ) ψ).coeFn_toLp,
    (memLp_testFunction_sigma (σ := σ) φ).coeFn_toLp,
    Lp.coeFn_sub (testToLpSigma (σ := σ) ψ) (testToLpSigma (σ := σ) φ)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply]; simp only [testToLpSigma, h1, h2, h3]; rfl

private lemma testToLpSigma_smul {σ : Measure (Euc d)} [IsFiniteMeasure σ]
    (c : ℝ) (ψ : 𝓓((⊤ : Opens (Euc d)), V)) :
    testToLpSigma (σ := σ) (c • ψ) = c • testToLpSigma (σ := σ) ψ := by
  ext1; filter_upwards [(memLp_testFunction_sigma (σ := σ) (c • ψ)).coeFn_toLp,
    (memLp_testFunction_sigma (σ := σ) ψ).coeFn_toLp,
    Lp.coeFn_smul c (testToLpSigma (σ := σ) ψ)] with x h1 h2 h3
  rw [h3, Pi.smul_apply]; simp only [testToLpSigma, h1, h2]; rfl

private lemma testToLpSigma_zero {σ : Measure (Euc d)} [IsFiniteMeasure σ] :
    testToLpSigma (σ := σ) (0 : 𝓓((⊤ : Opens (Euc d)), V)) = 0 := by
  ext1; filter_upwards [(memLp_testFunction_sigma (σ := σ) (0 : 𝓓((⊤ : Opens _), V))).coeFn_toLp,
    Lp.coeFn_zero V 1 σ] with x h1 h2
  simp only [testToLpSigma, h1, h2]; rfl

private lemma memBVA_testFunction (A : Euc d →L[ℝ] (V →L[ℝ] W)) (Ω : Opens (Euc d))
    (ψ : 𝓓((⊤ : Opens (Euc d)), V)) : MemBVA A volume Ω (ψ : Euc d → V) := by
  rw [memBVA_iff]
  refine ⟨(ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn, ?_⟩
  rw [ContDiff.aTotalVariationOn_eq_setLIntegral_enorm (ψ.contDiff.of_le (by simp))]
  have hAi : Integrable (firstOrderApply A (ψ : Euc d → V)) volume :=
    (contDiff_firstOrderApply A ψ.contDiff).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_firstOrderApply A ψ.hasCompactSupport)
  exact (setLIntegral_le_lintegral _ _).trans_lt hAi.2

private lemma setLIntegral_collar_testFunction_lt_top (A : Euc d →L[ℝ] (V →L[ℝ] W))
    (Ω : Opens (Euc d)) (h : ℝ) (ψ : 𝓓((⊤ : Opens (Euc d)), V)) :
    ∫⁻ z in ((Ω : Set (Euc d)) \ (collarOpen Ω h : Set _)),
      ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ < ⊤ := by
  have hTV := (memBVA_testFunction A Ω ψ).aTotalVariationOn_lt_top
  rw [ContDiff.aTotalVariationOn_eq_setLIntegral_enorm (ψ.contDiff.of_le (by simp))] at hTV
  exact (lintegral_mono_set sdiff_subset).trans_lt hTV

private lemma setLIntegral_collar_testFunction_toReal (A : Euc d →L[ℝ] (V →L[ℝ] W))
    (Ω : Opens (Euc d)) (h : ℝ) (ψ : 𝓓((⊤ : Opens (Euc d)), V)) :
    (∫⁻ z in ((Ω : Set (Euc d)) \ (collarOpen Ω h : Set _)),
        ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ).toReal = collarVar A Ω h (ψ : Euc d → V) := by
  have h1 := ContDiff.aTotalVariationOn_eq_setLIntegral_enorm (A := A) (μ := volume) (Ω := Ω)
    (ψ.contDiff.of_le (by simp))
  have h2 := ContDiff.aTotalVariationOn_eq_setLIntegral_enorm (A := A) (μ := volume)
    (Ω := collarOpen Ω h) (ψ.contDiff.of_le (by simp))
  have hfinV := (aTotalVariationOn_mono (collarOpen_le Ω h)).trans_lt
    (memBVA_testFunction A Ω ψ).aTotalVariationOn_lt_top
  have hadd : aTotalVariationOn A volume Ω (ψ : Euc d → V) =
      aTotalVariationOn A volume (collarOpen Ω h) (ψ : Euc d → V) +
      ∫⁻ z in ((Ω : Set _) \ (collarOpen Ω h : Set _)),
        ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ := by
    rw [h1, h2]; conv_lhs => rw [← union_sdiff_cancel (collarOpen_le Ω h)]
    exact lintegral_union
      (Ω.isOpen.measurableSet.diff (collarOpen Ω h).isOpen.measurableSet) disjoint_sdiff_self_right
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hfinV.ne (setLIntegral_collar_testFunction_lt_top A Ω h ψ).ne] at hreal
  dsimp only [collarVar]; linarith

private lemma collarVar_testFunction_add_le (A : Euc d →L[ℝ] (V →L[ℝ] W)) (Ω : Opens (Euc d))
    (h : ℝ) (ψ φ : 𝓓((⊤ : Opens (Euc d)), V)) :
    collarVar A Ω h ((ψ + φ : 𝓓((⊤ : Opens _), V)) : Euc d → V) ≤
      collarVar A Ω h (ψ : Euc d → V) + collarVar A Ω h (φ : Euc d → V) := by
  rw [← setLIntegral_collar_testFunction_toReal A Ω h (ψ + φ),
    ← setLIntegral_collar_testFunction_toReal A Ω h ψ,
    ← setLIntegral_collar_testFunction_toReal A Ω h φ]
  have h1 := (setLIntegral_collar_testFunction_lt_top A Ω h ψ).ne
  have h2 := (setLIntegral_collar_testFunction_lt_top A Ω h φ).ne
  rw [← ENNReal.toReal_add h1 h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ?_
  rw [← lintegral_add_left (contDiff_firstOrderApply A ψ.contDiff).continuous.eNorm.measurable]
  refine lintegral_mono fun z ↦ ?_
  change ‖firstOrderApply A ((ψ : Euc d → V) + (φ : Euc d → V)) z‖ₑ ≤ _
  rw [firstOrderApply_add A (ψ.contDiff.differentiable (by simp) z)
    (φ.contDiff.differentiable (by simp) z)]
  exact eNorm_add_le _ _

private lemma collarVar_testFunction_sub_le (A : Euc d →L[ℝ] (V →L[ℝ] W)) (Ω : Opens (Euc d))
    (h : ℝ) (ψ φ : 𝓓((⊤ : Opens (Euc d)), V)) :
    collarVar A Ω h ((ψ - φ : 𝓓((⊤ : Opens _), V)) : Euc d → V) ≤
      collarVar A Ω h (ψ : Euc d → V) + collarVar A Ω h (φ : Euc d → V) := by
  have hneg : collarVar A Ω h ((-φ : 𝓓((⊤ : Opens _), V)) : Euc d → V) =
      collarVar A Ω h (φ : Euc d → V) := by
    simp only [collarVar]
    change (aTotalVariationOn A volume Ω (-(φ : Euc d → V))).toReal -
      (aTotalVariationOn A volume (collarOpen Ω h) (-(φ : Euc d → V))).toReal = _
    rw [aTotalVariationOn_neg, aTotalVariationOn_neg]
  rw [sub_eq_add_neg, ← hneg]
  exact collarVar_testFunction_add_le A Ω h ψ (-φ)

private lemma aDerivMeasure_variation_collar_real (A : Euc d →L[ℝ] (V →L[ℝ] W))
    (Ω : Opens (Euc d)) (h : ℝ) (u : BVA A volume Ω) :
    (aDerivMeasure A volume Ω (u : Euc d → V)).variation.real
        ((Ω : Set _) \ (collarOpen Ω h : Set _)) = collarVar A Ω h (u : Euc d → V) := by
  let m := aDerivMeasure A volume Ω (u : Euc d → V)
  have : IsFiniteMeasure m.variation := isFiniteMeasure_variation_of_finiteDimensional m
  have hadd : m.variation (Ω : Set _) =
      m.variation (collarOpen Ω h : Set _) +
        m.variation ((Ω : Set _) \ (collarOpen Ω h : Set _)) := by
    conv_lhs => rw [← union_sdiff_cancel (collarOpen_le Ω h)]
    exact measure_union disjoint_sdiff_self_right
      (Ω.isOpen.measurableSet.diff (collarOpen Ω h).isOpen.measurableSet)
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    u.memBVA.aDerivMeasure_variation_eq le_rfl,
    u.memBVA.aDerivMeasure_variation_eq (collarOpen_le Ω h)] at hreal
  change (m.variation ((Ω : Set _) \ (collarOpen Ω h : Set _))).toReal = _
  dsimp only [collarVar]; linarith

private lemma eventually_collarVar_le (A : Euc d →L[ℝ] (V →L[ℝ] W)) (Ω : Opens (Euc d)) (h : ℝ)
    {u : ℕ → Euc d → V} (u₀ : BVA A volume Ω) (hu_bva : ∀ n, MemBVA A volume Ω (u n))
    (hstrict : StrictTendstoBVA A volume Ω u (u₀ : Euc d → V) atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, collarVar A Ω h (u n) ≤
      (aDerivMeasure A volume Ω (u₀ : Euc d → V)).variation.real
        ((Ω : Set _) \ (collarOpen Ω h : Set _)) + δ := by
  rw [aDerivMeasure_variation_collar_real A Ω h u₀]
  obtain ⟨hL1, hTV⟩ := (strictTendstoBVA_iff A volume Ω u (u₀ : Euc d → V) atTop).mp hstrict
  have hupper : ∀ᶠ n in atTop,
      (aTotalVariationOn A volume Ω (u n)).toReal < (aTotalVariationOn A volume Ω u₀).toReal +
        δ / 2 :=
    ((ENNReal.tendsto_toReal u₀.aTotalVariationOn_lt_top.ne).comp hTV).eventually
      (Iio_mem_nhds (by linarith))
  have hliminf : aTotalVariationOn A volume (collarOpen Ω h) u₀ ≤
      Filter.liminf (fun n ↦ aTotalVariationOn A volume (collarOpen Ω h) (u n)) atTop := by
    refine aTotalVariationOn_le_liminf
      (Eventually.of_forall fun n ↦
        ((hu_bva n).integrableOn.mono_set (collarOpen_le Ω h)).locallyIntegrableOn)
      ((u₀.integrableOn.mono_set (collarOpen_le Ω h)).locallyIntegrableOn) (fun K _ hKV ↦ ?_)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ bot_le)
      (fun n ↦ lintegral_mono_set (hKV.trans (collarOpen_le Ω h)))
  have hV_lt := (aTotalVariationOn_mono (collarOpen_le Ω h)).trans_lt u₀.aTotalVariationOn_lt_top
  have hlower : ∀ᶠ n in atTop,
      (aTotalVariationOn A volume (collarOpen Ω h) u₀).toReal - δ / 2 ≤
        (aTotalVariationOn A volume (collarOpen Ω h) (u n)).toReal := by
    by_cases h0 : (aTotalVariationOn A volume (collarOpen Ω h) u₀).toReal ≤ δ / 2
    · exact Eventually.of_forall fun n ↦ by
        linarith [ENNReal.toReal_nonneg (a := aTotalVariationOn A volume (collarOpen Ω h) (u n))]
    · push Not at h0
      have hlt : ENNReal.ofReal ((aTotalVariationOn A volume (collarOpen Ω h) u₀).toReal - δ / 2) <
          aTotalVariationOn A volume (collarOpen Ω h) u₀ := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hV_lt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt.trans_le hliminf)] with n hn
      have hVn_lt := (aTotalVariationOn_mono (collarOpen_le Ω h)).trans_lt
        (hu_bva n).aTotalVariationOn_lt_top
      rw [← ENNReal.ofReal_toReal hVn_lt.ne] at hn
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hn).le
  filter_upwards [hupper, hlower] with n h1 h2
  dsimp only [collarVar]; linarith

private lemma tendsto_toReal_zero_of_tendsto {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f n).toReal) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf

private lemma strictTendsto_l1_toReal {A : Euc d →L[ℝ] (V →L[ℝ] W)} {Ω : Opens (Euc d)}
    {u : ℕ → Euc d → V} {u₀ : Euc d → V} (h : StrictTendstoBVA A volume Ω u u₀ atTop) :
    Tendsto (fun n ↦ (∫⁻ x in (Ω : Set _), ‖u n x - u₀ x‖ₑ).toReal) atTop (𝓝 0) :=
  tendsto_toReal_zero_of_tendsto ((strictTendstoBVA_iff A volume Ω u u₀ atTop).mp h).1

private lemma tendsto_collar_measure_zero (Ω : Opens (Euc d))
    (hne : (frontier (Ω : Set (Euc d))).Nonempty)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (ν : Measure (Euc d)) [IsFiniteMeasure ν] :
    Tendsto (fun k : ℕ ↦ ν.real ((Ω : Set _) \ (collarOpen Ω (h₀ / (k + 1 : ℕ)) : Set _)))
      atTop (𝓝 0) := by
  let S : ℕ → Set (Euc d) := fun k ↦ (Ω : Set _) \ (collarOpen Ω (h₀ / (k + 1 : ℕ)) : Set _)
  have hanti : Antitone S := by
    intro k l hkl z hz; dsimp only [S] at hz ⊢; rw [diff_collarOpen_eq] at hz ⊢
    refine ⟨hz.1, hz.2.trans ?_⟩
    have hdiv : h₀ / (l + 1 : ℕ) ≤ h₀ / (k + 1 : ℕ) :=
      div_le_div_of_nonneg_left hh₀.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hmeas : ∀ k, NullMeasurableSet (S k) ν := fun k ↦
    (Ω.isOpen.measurableSet.diff (collarOpen Ω _).isOpen.measurableSet).nullMeasurableSet
  have hinter : ⋂ k : ℕ, S k = ∅ := by
    ext z; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hzΩ : z ∈ (Ω : Set (Euc d))
    · have hpos : 0 < Metric.infDist z (frontier (Ω : Set (Euc d))) :=
        (isClosed_frontier.notMem_iff_infDist_pos hne).mp fun hfr ↦
          hfr.2 (by rwa [Ω.isOpen.interior_eq])
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * h₀ / Metric.infDist z (frontier (Ω : Set _)))
      refine ⟨k, fun hmem ↦ ?_⟩
      dsimp only [S] at hmem; rw [diff_collarOpen_eq] at hmem
      have h1 : 2 * h₀ < (k + 1 : ℕ) * Metric.infDist z (frontier (Ω : Set _)) :=
        (div_lt_iff₀ hpos).mp (by push_cast; linarith)
      have h2 := mul_le_mul_of_nonneg_left hmem.2 (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))
      have hrhs : ((k + 1 : ℕ) : ℝ) * (2 * (h₀ / (k + 1 : ℕ))) = 2 * h₀ := by field_simp
      linarith
    · exact ⟨0, fun hmem ↦ hzΩ hmem.1⟩
  have htend : Tendsto (fun k ↦ ν (S k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top ν (S 0)⟩
    rwa [hinter, measure_empty] at h
  simpa only [Measure.real_def, S] using tendsto_toReal_zero_of_tendsto htend

private lemma real_collarBound_testFunction {A : Euc d →L[ℝ] (V →L[ℝ] W)} {Ω : Opens (Euc d)}
    {σ : Measure (Euc d)} [IsFiniteMeasure σ] {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (ψ : 𝓓((⊤ : Opens (Euc d)), V))
    (hbound : ∫⁻ x, ‖(ψ : Euc d → V) x‖ₑ ∂σ ≤
      ENNReal.ofReal (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ) +
      ENNReal.ofReal C *
        (∫⁻ z in {z ∈ (Ω : Set _) | Metric.infDist z (frontier (Ω : Set _)) ≤ 2 * h},
          ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ)) :
    ‖testToLpSigma (σ := σ) ψ‖ ≤
      (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ).toReal +
      C * collarVar A Ω h (ψ : Euc d → V) := by
  have h1_lt : ∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ < ⊤ :=
    (memBVA_testFunction A Ω ψ).integrableOn.2
  have h2_lt := setLIntegral_collar_testFunction_lt_top A Ω h ψ
  rw [← diff_collarOpen_eq Ω h] at hbound
  have hne1 : ENNReal.ofReal (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_lt.ne
  have hne2 : ENNReal.ofReal C * (∫⁻ z in ((Ω : Set _) \ (collarOpen Ω h : Set _)),
      ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_lt.ne
  rw [norm_testToLpSigma]
  calc (∫⁻ x, ‖(ψ : Euc d → V) x‖ₑ ∂σ).toReal
      ≤ (ENNReal.ofReal (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ) +
          ENNReal.ofReal C * (∫⁻ z in ((Ω : Set _) \ (collarOpen Ω h : Set _)),
            ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hbound
    _ = (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ).toReal +
        C * collarVar A Ω h (ψ : Euc d → V) := by
        rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hC.le,
          setLIntegral_collar_testFunction_toReal A Ω h ψ]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma lintegral_enorm_add_toReal_le {μ : Measure (Euc d)} {f g : Euc d → V}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫⁻ z, ‖f z + g z‖ₑ ∂μ).toReal ≤ (∫⁻ z, ‖f z‖ₑ ∂μ).toReal + (∫⁻ z, ‖g z‖ₑ ∂μ).toReal := by
  rw [← ENNReal.toReal_add hf.2.ne hg.2.ne]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩) ?_
  rw [← lintegral_add_left' hf.aestronglyMeasurable.eNorm]
  exact lintegral_mono fun z ↦ eNorm_add_le (f z) (g z)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma lintegral_enorm_sub_toReal_le {μ : Measure (Euc d)} {f g : Euc d → V}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫⁻ z, ‖f z - g z‖ₑ ∂μ).toReal ≤ (∫⁻ z, ‖f z‖ₑ ∂μ).toReal + (∫⁻ z, ‖g z‖ₑ ∂μ).toReal := by
  simpa only [Pi.neg_apply, ← sub_eq_add_neg,
    eNorm_neg] using lintegral_enorm_add_toReal_le hf hg.neg

private lemma tendsto_testToLpSigma_sub_zero_of_strictTendsto
    {A : Euc d →L[ℝ] (V →L[ℝ] W)} {Ω : Opens (Euc d)} (hne : (frontier (Ω : Set (Euc d))).Nonempty)
    {σ : Measure (Euc d)} [IsFiniteMeasure σ] {C h₀ : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀)
    (hcollar : ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ ψ : 𝓓((⊤ : Opens (Euc d)), V),
      ∫⁻ x, ‖(ψ : Euc d → V) x‖ₑ ∂σ ≤
        ENNReal.ofReal (C / h) * (∫⁻ z in (Ω : Set _), ‖(ψ : Euc d → V) z‖ₑ) +
        ENNReal.ofReal C *
          (∫⁻ z in {z ∈ (Ω : Set _) | Metric.infDist z (frontier (Ω : Set _)) ≤ 2 * h},
            ‖firstOrderApply A (ψ : Euc d → V) z‖ₑ))
    {u : BVA A volume Ω} {ψ φ : ℕ → 𝓓((⊤ : Opens (Euc d)), V)}
    (hψ : StrictTendstoBVA A volume Ω (fun n ↦ (ψ n : Euc d → V)) (u : Euc d → V) atTop)
    (hφ : StrictTendstoBVA A volume Ω (fun n ↦ (φ n : Euc d → V)) (u : Euc d → V) atTop) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ‖testToLpSigma (σ := σ) (ψ n) - testToLpSigma (σ := σ) (φ m)‖ < ε := by
  intro ε hε
  let m₀ := aDerivMeasure A volume Ω (u : Euc d → V)
  have : IsFiniteMeasure m₀.variation := isFiniteMeasure_variation_of_finiteDimensional m₀
  obtain ⟨k, hk⟩ := ((tendsto_collar_measure_zero Ω hne hh₀ m₀.variation).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (6 * C)))).exists
  let h : ℝ := h₀ / (k + 1 : ℕ)
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ h₀ := div_le_self hh₀.le (by norm_cast; omega)
  have htightψ := eventually_collarVar_le A Ω h u (fun n ↦ memBVA_testFunction A Ω (ψ n)) hψ
    (by positivity : (0 : ℝ) < ε / (6 * C))
  have htightφ := eventually_collarVar_le A Ω h u (fun n ↦ memBVA_testFunction A Ω (φ n)) hφ
    (by positivity : (0 : ℝ) < ε / (6 * C))
  have hev1 := (tendsto_toReal_zero_of_tendsto
    ((strictTendstoBVA_iff A volume Ω _ _ atTop).mp hψ).1).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < ε * h / (6 * C)))
  have hev2 := (tendsto_toReal_zero_of_tendsto
    ((strictTendstoBVA_iff A volume Ω _ _ atTop).mp hφ).1).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < ε * h / (6 * C)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((htightψ.and htightφ).and (hev1.and hev2))
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hbn := real_collarBound_testFunction (A := A) (Ω := Ω) (σ := σ) hC hh0 (ψ n - φ m)
    (hcollar ⟨hh0, hh1⟩ (ψ n - φ m))
  rw [testToLpSigma_sub] at hbn
  have hcol := collarVar_testFunction_sub_le A Ω h (ψ n) (φ m)
  have hl1 : (∫⁻ z in (Ω : Set _), ‖((ψ n - φ m : 𝓓((⊤ : Opens _), V)) : Euc d → V) z‖ₑ).toReal ≤
      (∫⁻ z in (Ω : Set _), ‖(ψ n : Euc d → V) z - u z‖ₑ).toReal +
      (∫⁻ z in (Ω : Set _), ‖(φ m : Euc d → V) z - u z‖ₑ).toReal := by
    have hEq : (fun z ↦ ‖((ψ n - φ m : 𝓓((⊤ : Opens _), V)) : Euc d → V) z‖ₑ) =
        fun z ↦ ‖((ψ n : Euc d → V) z - u z) - ((φ m : Euc d → V) z - u z)‖ₑ := by
      ext z; change ‖(ψ n : Euc d → V) z - φ m z‖ₑ = _; congr 1; abel
    rw [hEq]
    exact lintegral_enorm_sub_toReal_le
      ((memBVA_testFunction A Ω (ψ n)).integrableOn.sub u.integrableOn)
      ((memBVA_testFunction A Ω (φ m)).integrableOn.sub u.integrableOn)
  have hN_n := hN n hn; have hN_m := hN m hm
  have hterm1 : (C / h) * (∫⁻ z in (Ω : Set _),
      ‖((ψ n - φ m : 𝓓((⊤ : Opens _), V)) : Euc d → V) z‖ₑ).toReal < ε / 3 := by
    calc (C / h) * _ < (C / h) * (2 * (ε * h / (6 * C))) :=
          mul_lt_mul_of_pos_left (by linarith [hN_n.2.1, hN_m.2.2]) (by positivity)
      _ = ε / 3 := by field_simp; ring
  have hterm2 : C * collarVar A Ω h ((ψ n - φ m : 𝓓((⊤ : Opens _), V)) : Euc d →
    V) < 2 * ε / 3 := by
    calc C * _ < C * (4 * (ε / (6 * C))) :=
          mul_lt_mul_of_pos_left (by linarith [hN_n.1.1, hN_m.1.2, hk]) hC
      _ = 2 * ε / 3 := by field_simp; ring
  linarith

end TraceConstruction

/-- **Breit–Diening–Gmeineder boundary trace existence theorem for $\mathbb{C}$-elliptic
$\mathrm{BV}^{\mathbb{A}}$ spaces.**
On any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, for any $\mathbb{C}$-elliptic
constant-coefficient homogeneous first-order symbol `A`, there exists a bounded linear trace
operator `T : BVA A volume Omega →L[ℝ] Lp V 1 ((μHE[d - 1]).restrict (frontier Omega))` that agrees
$\mathcal{H}^{d-1}\llcorner \partial\Omega$-a.e. with continuous functions on $\overline{\Omega}$
and is sequentially continuous from strict convergence in $\mathrm{BV}^{\mathbb{A}}(\Omega)$ to the
$L^1(\partial\Omega)$ norm topology. -/
theorem exists_frontierTraceCLM_of_isCEllipticSymbol {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : BVA A volume Omega →L[ℝ]
        Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (Omega : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ (u : BVA A volume Omega) (f : EuclideanSpace ℝ (Fin d) → V),
        ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) →
        (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Omega] f →
        (T u : EuclideanSpace ℝ (Fin d) → V)
          =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (frontier (Omega : Set (EuclideanSpace ℝ (Fin d))))] f) ∧
      (∀ (u : ℕ → BVA A volume Omega) (u0 : BVA A volume Omega),
        StrictTendstoBVA A volume Omega (fun n ↦ (u n : EuclideanSpace ℝ (Fin d) → V))
          (u0 : EuclideanSpace ℝ (Fin d) → V) atTop →
        Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u0))) := by
  let E := Euc d
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Omega : Set E))
  rcases (frontier (Omega : Set E)).eq_empty_or_nonempty with hfr | hne
  · refine ⟨0, fun _ f _ _ ↦ ?_, fun _ _ _ ↦ tendsto_const_nhds⟩
    have hσ0 : σ = 0 := by simp [σ, hfr]
    change ((0 : Lp V 1 σ) : E → V) =ᵐ[σ] f; rw [hσ0]; simp [Filter.EventuallyEq]
  have hbdd : Bornology.IsBounded (Omega : Set E) := (isBoundedLipschitzDomain_iff.mp hOmega).1
  have hσ_fin : IsFiniteMeasure σ :=
    hOmega.isLipschitzHypersurface_frontier.isFiniteMeasure_restrict_of_isBounded
      (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨C, h₀, hC, hh₀, hcollar⟩ :=
    exists_frontierCollarBound_testFunction_of_isCEllipticSymbol hA hOmega
  -- Domino A & B: Cauchy convergence and uniqueness of the trace limit
  have hex_lim : ∀ u : BVA A volume Omega, ∃ y : Lp V 1 σ, ∀ ψ : ℕ → 𝓓((⊤ : Opens E), V),
      StrictTendstoBVA A volume Omega (fun n ↦ (ψ n : E → V)) (u : E → V) atTop →
      Tendsto (fun n ↦ testToLpSigma (σ := σ) (ψ n)) atTop (𝓝 y) := by
    intro u
    obtain ⟨ψ₀, hψ₀⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega u
    have hcauchy : CauchySeq (fun n ↦ testToLpSigma (σ := σ) (ψ₀ n)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := tendsto_testToLpSigma_sub_zero_of_strictTendsto (σ := σ) hne hC hh₀
        hcollar hψ₀ hψ₀ ε hε
      exact ⟨N, fun n hn m hm ↦ by rw [dist_eq_norm]; exact hN n hn m hm⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, fun φ hφ ↦ ?_⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := tendsto_testToLpSigma_sub_zero_of_strictTendsto (σ := σ) hne hC hh₀
      hcollar hφ hψ₀ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    calc dist (testToLpSigma (σ := σ) (φ n)) y
        ≤ dist (testToLpSigma (σ := σ) (φ n)) (testToLpSigma (σ := σ) (ψ₀ n)) +
          dist (testToLpSigma (σ := σ) (ψ₀ n)) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by rw [dist_eq_norm]; exact hN₁ n (le_of_max_le_left hn) n (le_of_max_le_left hn))
          (hN₂ n (le_of_max_le_right hn))
      _ = ε := add_halves ε
  choose T_fun hT_fun using hex_lim
  -- Domino C: collar bound for T_fun u
  have hT_collar : ∀ (u : BVA A volume Omega) {h : ℝ}, h ∈ Set.Ioc 0 h₀ →
      ‖T_fun u‖ ≤ (C / h) * ‖u.toLp‖ + C * (aDerivMeasure A volume Omega (u : E → V)).variation.real
        ((Omega : Set E) \ (collarOpen Omega h : Set E)) := by
    intro u h ⟨hh0, hh1⟩
    obtain ⟨ψ, hψ⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega u
    have hL1_tend : Tendsto (fun n ↦ (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z‖ₑ).toReal)
        atTop (𝓝 ‖u.toLp‖) := by
      have hu_norm : ‖u.toLp‖ = (∫⁻ z in (Omega : Set E), ‖(u : E → V) z‖ₑ).toReal := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u.toLp)]
      rw [hu_norm, Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (strictTendsto_l1_toReal hψ) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z‖ₑ).toReal ≤
          (∫⁻ z in (Omega : Set E), ‖(u : E → V) z‖ₑ).toReal +
          (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z - u z‖ₑ).toReal := by
        have hEq : (fun z ↦ ‖(ψ n : E → V) z‖ₑ) =
            fun z ↦ ‖(u : E → V) z + ((ψ n : E → V) z - u z)‖ₑ := by ext z; congr 1; abel
        rw [hEq]
        exact lintegral_enorm_add_toReal_le u.integrableOn
          ((memBVA_testFunction A Omega (ψ n)).integrableOn.sub u.integrableOn)
      have h2 : (∫⁻ z in (Omega : Set E), ‖(u : E → V) z‖ₑ).toReal ≤
          (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z‖ₑ).toReal +
          (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z - u z‖ₑ).toReal := by
        have hEq : (fun z ↦ ‖(u : E → V) z‖ₑ) =
            fun z ↦ ‖(ψ n : E → V) z - ((ψ n : E → V) z - u z)‖ₑ := by ext z; congr 1; abel
        rw [hEq]
        exact lintegral_enorm_sub_toReal_le (memBVA_testFunction A Omega (ψ n)).integrableOn
          ((memBVA_testFunction A Omega (ψ n)).integrableOn.sub u.integrableOn)
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNn
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htight := eventually_collarVar_le A Omega h u (fun n ↦ memBVA_testFunction A Omega (ψ n))
      hψ (by positivity : (0 : ℝ) < ε / (2 * C))
    have hev_le : ∀ᶠ n in atTop, ‖testToLpSigma (σ := σ) (ψ n)‖ ≤
        (C / h) * (∫⁻ z in (Omega : Set E), ‖(ψ n : E → V) z‖ₑ).toReal +
        C * ((aDerivMeasure A volume Omega (u : E → V)).variation.real
          ((Omega : Set E) \ (collarOpen Omega h : Set E)) + ε / (2 * C)) := by
      filter_upwards [htight] with n hn
      have hbn := real_collarBound_testFunction (A := A) (Ω := Omega) (σ := σ) hC hh0 (ψ n)
        (hcollar ⟨hh0, hh1⟩ (ψ n))
      nlinarith
    have hle' := le_of_tendsto_of_tendsto (hT_fun u ψ hψ).norm
      ((tendsto_const_nhds.mul hL1_tend).add tendsto_const_nhds) hev_le
    have hCeq : C * (ε / (2 * C)) = ε / 2 := by field_simp
    nlinarith
  have hT_add : ∀ u v : BVA A volume Omega, T_fun (u + v) = T_fun u + T_fun v := by
    intro u v
    obtain ⟨ψ, hψ⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega u
    obtain ⟨φ, hφ⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega v
    obtain ⟨χ, hχ⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega (u + v)
    suffices h0 : ‖T_fun u + T_fun v - T_fun (u + v)‖ ≤ 0 by
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    let mu := aDerivMeasure A volume Omega (u : E → V)
    let mv := aDerivMeasure A volume Omega (v : E → V)
    let muv := aDerivMeasure A volume Omega ((u + v : BVA A volume Omega) : E → V)
    have : IsFiniteMeasure mu.variation := isFiniteMeasure_variation_of_finiteDimensional mu
    have : IsFiniteMeasure mv.variation := isFiniteMeasure_variation_of_finiteDimensional mv
    have : IsFiniteMeasure muv.variation := isFiniteMeasure_variation_of_finiteDimensional muv
    have hδ : 0 < ε / (9 * C) := by positivity
    obtain ⟨k, hku, hkv, hkuv⟩ :=
      (((tendsto_collar_measure_zero Omega hne hh₀ mu.variation).eventually (Iio_mem_nhds hδ)).and
        (((tendsto_collar_measure_zero Omega hne hh₀ mv.variation).eventually (Iio_mem_nhds hδ)).and
          ((tendsto_collar_measure_zero Omega hne hh₀ muv.variation).eventually
            (Iio_mem_nhds hδ)))).exists
    let h : ℝ := h₀ / (k + 1 : ℕ)
    have hh0 : 0 < h := by positivity
    have hh1 : h ≤ h₀ := div_le_self hh₀.le (by norm_cast; omega)
    have htu' := eventually_collarVar_le A Omega h u (fun n ↦ memBVA_testFunction A Omega (ψ n))
      hψ hδ
    have htv' := eventually_collarVar_le A Omega h v (fun n ↦ memBVA_testFunction A Omega (φ n))
      hφ hδ
    have htuv' := eventually_collarVar_le A Omega h (u + v)
      (fun n ↦ memBVA_testFunction A Omega (χ n)) hχ hδ
    have hL1_comb : Tendsto (fun n ↦ (∫⁻ z in (Omega : Set E),
        ‖((ψ n + φ n - χ n : 𝓓((⊤ : Opens E), V)) : E → V) z‖ₑ).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) (by
        have h3 := ((strictTendsto_l1_toReal hψ).add (strictTendsto_l1_toReal hφ)).add
          (strictTendsto_l1_toReal hχ)
        simpa only [zero_add] using h3)
      have hae : ((u + v : BVA A volume Omega) : E → V) =ᵐ[volume.restrict (Omega : Set E)]
          (u : E → V) + (v : E → V) := by
        change ((u + v).toLp : E → V) =ᵐ[_] (u.toLp : E → V) + (v.toLp : E → V)
        rw [BVA.toLp_add]; exact Lp.coeFn_add u.toLp v.toLp
      have hcongr : ∫⁻ z in (Omega : Set E),
            ‖((ψ n + φ n - χ n : 𝓓((⊤ : Opens E), V)) : E → V) z‖ₑ =
          ∫⁻ z in (Omega : Set E), ‖(((ψ n : E → V) z - u z) + ((φ n : E → V) z - v z)) -
            ((χ n : E → V) z - ((u + v : BVA A volume Omega) : E → V) z)‖ₑ := by
        refine lintegral_congr_ae ?_; filter_upwards [hae] with z hz
        change ‖(ψ n : E → V) z + (φ n : E → V) z - (χ n : E → V) z‖ₑ = _
        rw [hz]; simp only [Pi.add_apply]; congr 1; abel
      rw [hcongr]
      have hI1 := (memBVA_testFunction A Omega (ψ n)).integrableOn.sub u.integrableOn
      have hI2 := (memBVA_testFunction A Omega (φ n)).integrableOn.sub v.integrableOn
      have hI3 := (memBVA_testFunction A Omega (χ n)).integrableOn.sub (u + v).integrableOn
      have h12 := lintegral_enorm_add_toReal_le hI1 hI2
      have h123 := lintegral_enorm_sub_toReal_le (hI1.add hI2) hI3
      simp only [Pi.add_apply, Pi.sub_apply] at h12 h123; linarith
    have hnorm_tend : Tendsto (fun n ↦ ‖testToLpSigma (σ := σ) (ψ n + φ n - χ n)‖) atTop
        (𝓝 ‖T_fun u + T_fun v - T_fun (u + v)‖) := by
      simp_rw [testToLpSigma_sub, testToLpSigma_add]
      exact (((hT_fun u ψ hψ).add (hT_fun v φ hφ)).sub (hT_fun (u + v) χ hχ)).norm
    have hbound_ev : ∀ᶠ n in atTop, ‖testToLpSigma (σ := σ) (ψ n + φ n - χ n)‖ ≤
        (C / h) * (∫⁻ z in (Omega : Set E),
          ‖((ψ n + φ n - χ n : 𝓓((⊤ : Opens E), V)) : E → V) z‖ₑ).toReal +
        C * (6 * (ε / (9 * C))) := by
      filter_upwards [htu', htv', htuv'] with n h1 h2 h3
      have hraw := real_collarBound_testFunction (A := A) (Ω := Omega) (σ := σ) hC hh0
        (ψ n + φ n - χ n) (hcollar ⟨hh0, hh1⟩ (ψ n + φ n - χ n))
      have hcol1 := collarVar_testFunction_sub_le A Omega h (ψ n + φ n) (χ n)
      have hcol2 := collarVar_testFunction_add_le A Omega h (ψ n) (φ n)
      nlinarith [hku, hkv, hkuv]
    have hlim_rhs : Tendsto (fun n ↦ (C / h) * (∫⁻ z in (Omega : Set E),
          ‖((ψ n + φ n - χ n : 𝓓((⊤ : Opens E), V)) : E → V) z‖ₑ).toReal +
          C * (6 * (ε / (9 * C)))) atTop (𝓝 (C * (6 * (ε / (9 * C))))) := by
      simpa using ((tendsto_const_nhds (x := C / h)).mul hL1_comb).add
        (tendsto_const_nhds (x := C * (6 * (ε / (9 * C)))))
    have hle := le_of_tendsto_of_tendsto hnorm_tend hlim_rhs hbound_ev
    have hsimp : C * (6 * (ε / (9 * C))) = 2 * ε / 3 := by field_simp; ring
    linarith
  have hT_smul : ∀ (c : ℝ) (u : BVA A volume Omega), T_fun (c • u) = c • T_fun u := by
    intro c u; by_cases hc : c = 0
    · subst hc; rw [zero_smul, zero_smul]
      have h0 : StrictTendstoBVA A volume Omega (fun _ : ℕ ↦ ((0 : 𝓓((⊤ : Opens E), V)) : E → V))
          ((0 : BVA A volume Omega) : E → V) atTop := by
        have hcoe : ((0 : BVA A volume Omega) : E → V) =ᵐ[volume.restrict (Omega : Set E)] 0 := by
          change ((0 : BVA A volume Omega).toLp : E → V) =ᵐ[_] 0
          rw [BVA.toLp_zero]; exact Lp.coeFn_zero V 1 _
        rw [strictTendstoBVA_iff]; refine ⟨tendsto_const_nhds.congr fun _ ↦ Eq.symm ?_, ?_⟩
        · exact (lintegral_eq_zero_iff' ((memBVA_testFunction A Omega 0).integrableOn.sub
            (0 : BVA A volume Omega).integrableOn).aestronglyMeasurable.eNorm).mpr
            (by filter_upwards [hcoe] with z hz
                change ‖(0 : V) - ((0 : BVA A volume Omega) : E → V) z‖ₑ = 0; rw [hz]; simp)
        · rw [aTotalVariationOn_congr_ae hcoe, aTotalVariationOn_zero]
          exact tendsto_const_nhds.congr fun _ ↦
            (aTotalVariationOn_zero (A := A) (μ := volume) (Ω := Omega)).symm
      have ht := hT_fun 0 (fun _ ↦ 0) h0; simp only [testToLpSigma_zero] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · obtain ⟨ψ, hψ⟩ := exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega u
      have hcψ : StrictTendstoBVA A volume Omega
          (fun n ↦ ((c • ψ n : 𝓓((⊤ : Opens E), V)) : E → V))
          ((c • u : BVA A volume Omega) : E → V) atTop := by
        have hcoe : ((c • u : BVA A volume Omega) : E → V) =ᵐ[volume.restrict (Omega : Set E)]
            c • (u : E → V) := by
          change ((c • u).toLp : E → V) =ᵐ[_] c • (u.toLp : E → V)
          rw [BVA.toLp_smul]; exact Lp.coeFn_smul c u.toLp
        obtain ⟨hL1, hTV⟩ := (strictTendstoBVA_iff A volume Omega _ _ atTop).mp hψ
        rw [strictTendstoBVA_iff]; refine ⟨?_, ?_⟩
        · have heq : (fun n ↦ ∫⁻ x in (Omega : Set E),
              ‖((c • ψ n : 𝓓((⊤ : Opens E), V)) : E → V) x -
                ((c • u : BVA A volume Omega) : E → V) x‖ₑ) =
              fun n ↦ ‖c‖ₑ * ∫⁻ x in (Omega : Set E), ‖(ψ n : E → V) x - u x‖ₑ := by
            ext n; rw [← lintegral_const_mul' _ _ eNorm_ne_top]
            refine lintegral_congr_ae ?_; filter_upwards [hcoe] with z hz
            change ‖c • (ψ n : E → V) z - ((c • u : BVA A volume Omega) : E → V) z‖ₑ = _
            rw [hz, Pi.smul_apply, ← smul_sub, eNorm_smul]
          rw [heq]; simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL1 (Or.inr eNorm_ne_top)
        · rw [aTotalVariationOn_congr_ae hcoe, aTotalVariationOn_smul]
          have heq : (fun n ↦ aTotalVariationOn A volume Omega
              ((c • ψ n : 𝓓((⊤ : Opens E), V)) : E → V)) =
              fun n ↦ ‖c‖ₑ * aTotalVariationOn A volume Omega (ψ n : E → V) := by
            ext n; exact aTotalVariationOn_smul c
          rw [heq]; exact ENNReal.Tendsto.const_mul hTV (Or.inr eNorm_ne_top)
      have ht1 := hT_fun (c • u) (fun n ↦ c • ψ n) hcψ; simp only [testToLpSigma_smul] at ht1
      exact tendsto_nhds_unique ht1 ((hT_fun u ψ hψ).const_smul c)
  let T_lin : BVA A volume Omega →ₗ[ℝ] Lp V 1 σ := ⟨⟨T_fun, hT_add⟩, hT_smul⟩
  have hT_bound : ∀ u : BVA A volume Omega, ‖T_lin u‖ ≤ (C * max h₀⁻¹ 1) * ‖u‖ := fun u ↦ by
    have h1 := hT_collar u (h := h₀) ⟨hh₀, le_rfl⟩
    have hvar_le : (aDerivMeasure A volume Omega (u : E → V)).variation.real
        ((Omega : Set E) \ (collarOpen Omega h₀ : Set E)) ≤
        (aTotalVariationOn A volume Omega (u : E → V)).toReal := by
      rw [aDerivMeasure_variation_collar_real A Omega h₀ u]; dsimp only [collarVar]
      linarith [ENNReal.toReal_nonneg (a := aTotalVariationOn A volume (collarOpen Omega h₀) u)]
    have hle1 : C / h₀ ≤ C * max h₀⁻¹ 1 := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le
    have hle2 : C ≤ C * max h₀⁻¹ 1 := by
      simpa using mul_le_mul_of_nonneg_left (le_max_right h₀⁻¹ 1) hC.le
    change ‖T_fun u‖ ≤ _
    calc ‖T_fun u‖ ≤ (C / h₀) * ‖u.toLp‖ + C * (aTotalVariationOn A volume Omega u).toReal := by
          nlinarith
      _ ≤ (C * max h₀⁻¹ 1) * ‖u.toLp‖ +
          (C * max h₀⁻¹ 1) * (aTotalVariationOn A volume Omega u).toReal := by gcongr
      _ = (C * max h₀⁻¹ 1) * ‖u‖ := by rw [← mul_add, ← BVA.norm_def u]
  let T : BVA A volume Omega →L[ℝ] Lp V 1 σ := T_lin.mkContinuous (C * max h₀⁻¹ 1) hT_bound
  refine ⟨T, ?_, ?_⟩
  -- Domino F: agreement with continuous functions on closure Omega
  · intro u f hf huf
    obtain ⟨ψ, hψ_strict, hψ_unif⟩ :=
      exists_testFunction_strictTendsto_and_uniformOn_frontier A hOmega u
    have hf_cont_fr : ContinuousOn f (frontier (Omega : Set E)) := hf.mono frontier_subset_closure
    obtain ⟨B, hB⟩ := (isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)).exists_bound_of_continuousOn hf_cont_fr
    have hf_memLp : MemLp f 1 σ :=
      MemLp.of_bound (hf_cont_fr.aestronglyMeasurable isClosed_frontier.measurableSet) B
        (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hB)
    have htoLp_tend : Tendsto (fun n ↦ testToLpSigma (σ := σ) (ψ n)) atTop
        (𝓝 (hf_memLp.toLp f)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let Mσ : ℝ := (σ univ).toReal + 1; have hMσ : 0 < Mσ := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hψ_unif f hf huf) (ε / Mσ) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have hle : ∫⁻ x, ‖((testToLpSigma (σ := σ) (ψ n) - hf_memLp.toLp f : Lp V 1 σ) : E → V) x‖ₑ
          ∂σ ≤ ENNReal.ofReal (ε / Mσ) * σ univ := by
        calc ∫⁻ x, ‖((testToLpSigma (σ := σ) (ψ n) - hf_memLp.toLp f : Lp V 1 σ) : E → V) x‖ₑ ∂σ
            = ∫⁻ x, ‖(ψ n : E → V) x - f x‖ₑ ∂σ := by
              refine lintegral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (testToLpSigma (σ := σ) (ψ n)) (hf_memLp.toLp f),
                (memLp_testFunction_sigma (σ := σ) (ψ n)).coeFn_toLp, hf_memLp.coeFn_toLp]
                with x h1 h2 h3
              change _ = _ at h1 h2 h3; rw [h1, Pi.sub_apply]
              change ‖((memLp_testFunction_sigma (σ := σ) (ψ n)).toLp _ : E → V) x -
                ((hf_memLp.toLp f : Lp V 1 σ) : E → V) x‖ₑ = _; rw [h2, h3]
          _ ≤ ∫⁻ _x, ENNReal.ofReal (ε / Mσ) ∂σ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
              rw [← ofReal_norm]
              have hNx := (hN n hn x hx).le; rw [dist_comm, dist_eq_norm] at hNx
              exact ENNReal.ofReal_le_ofReal hNx
          _ = ENNReal.ofReal (ε / Mσ) * σ univ := by simp
      calc (∫⁻ x, ‖((testToLpSigma (σ := σ) (ψ n) - hf_memLp.toLp f : Lp V 1 σ) : E → V) x‖ₑ
              ∂σ).toReal
          ≤ (ENNReal.ofReal (ε / Mσ) * σ univ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle
        _ = (ε / Mσ) * (σ univ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        _ < (ε / Mσ) * Mσ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε hMσ.ne'
    change ((T_fun u : Lp V 1 σ) : E → V) =ᵐ[σ] f
    rw [tendsto_nhds_unique (hT_fun u ψ hψ_strict) htoLp_tend]; exact hf_memLp.coeFn_toLp
  · intro u u₀ hstrict
    rw [Metric.tendsto_atTop]; intro ε hε
    let m₀ := aDerivMeasure A volume Omega (u₀ : E → V)
    have : IsFiniteMeasure m₀.variation := isFiniteMeasure_variation_of_finiteDimensional m₀
    obtain ⟨k, hk⟩ := ((tendsto_collar_measure_zero Omega hne hh₀ m₀.variation).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (6 * C)))).exists
    let h : ℝ := h₀ / (k + 1 : ℕ)
    have hh0 : 0 < h := by positivity
    have hh1 : h ≤ h₀ := div_le_self hh₀.le (by norm_cast; omega)
    have htight := eventually_collarVar_le A Omega h u₀ (fun n ↦ (u n).memBVA) hstrict
      (by positivity : (0 : ℝ) < ε / (3 * C))
    have hL1 : Tendsto (fun n ↦ ‖(u n - u₀).toLp‖) atTop (𝓝 0) := by
      have hrew : ∀ n, ‖(u n - u₀).toLp‖ =
          (∫⁻ z in (Omega : Set E), ‖(u n : E → V) z - u₀ z‖ₑ).toReal := fun n ↦ by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]; congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u n).toLp u₀.toLp] with z hz
        have hsub : (u n - u₀).toLp = (u n).toLp - u₀.toLp := BVA.toLp_sub (u n) u₀
        change ‖((u n - u₀).toLp : E → V) z‖ₑ = _; rw [hsub, hz]; rfl
      simp only [hrew]; exact strictTendsto_l1_toReal hstrict
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htight.and
      (hL1.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε * h / (3 * C)))))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hcol := hT_collar (u n - u₀) ⟨hh0, hh1⟩
    have hvar_sub :
        (aDerivMeasure A volume Omega ((u n - u₀ : BVA A volume Omega) : E → V)).variation.real
          ((Omega : Set E) \ (collarOpen Omega h : Set E)) ≤
        (aDerivMeasure A volume Omega (u n : E → V)).variation.real
          ((Omega : Set E) \ (collarOpen Omega h : Set E)) +
        m₀.variation.real ((Omega : Set E) \ (collarOpen Omega h : Set E)) := by
      have hdm : aDerivMeasure A volume Omega ((u n - u₀ : BVA A volume Omega) : E → V) =
          aDerivMeasure A volume Omega (u n : E → V) - m₀ := by
        rw [aDerivMeasure_congr_ae (BVA.coeFn_sub (u n) u₀),
          aDerivMeasure_sub (u n).memBVA u₀.memBVA]
      have : IsFiniteMeasure (aDerivMeasure A volume Omega (u n : E → V)).variation :=
        isFiniteMeasure_variation_of_finiteDimensional _
      rw [hdm]
      have hle := VectorMeasure.variation_sub_le
        (μ := aDerivMeasure A volume Omega (u n : E → V)) (ν := m₀)
        ((Omega : Set E) \ (collarOpen Omega h : Set E))
      rw [add_apply] at hle
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        measure_ne_top _ _⟩) hle
    have hNn := hN n hn
    have hvar_un : (aDerivMeasure A volume Omega (u n : E → V)).variation.real
        ((Omega : Set E) \ (collarOpen Omega h : Set E)) ≤
        m₀.variation.real ((Omega : Set E) \ (collarOpen Omega h : Set E)) + ε / (3 * C) := by
      rw [aDerivMeasure_variation_collar_real A Omega h (u n)]; exact hNn.1
    have hterm1 : (C / h) * ‖(u n - u₀).toLp‖ < ε / 3 := by
      calc (C / h) * ‖(u n - u₀).toLp‖ < (C / h) * (ε * h / (3 * C)) :=
            mul_lt_mul_of_pos_left hNn.2 (by positivity)
        _ = ε / 3 := by field_simp
    have hterm2 : C * (aDerivMeasure A volume Omega
          ((u n - u₀ : BVA A volume Omega) : E → V)).variation.real
          ((Omega : Set E) \ (collarOpen Omega h : Set E)) < 2 * ε / 3 := by
      calc C * _ < C * (2 * (ε / (6 * C)) + ε / (3 * C)) :=
            mul_lt_mul_of_pos_left (by linarith) hC
        _ = 2 * ε / 3 := by field_simp; ring
    have : ‖T (u n - u₀)‖ = ‖T_fun (u n - u₀)‖ := rfl
    linarith

end PaperLib.OperatorBV
