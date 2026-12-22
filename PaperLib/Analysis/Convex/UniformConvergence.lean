/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.FiniteDimConvergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Segmentwise Convexity, Dense-to-Uniform Convex Convergence, and Monotone Interval Convergence

Finite-dimensional Rockafellar convex convergence from dense subsets, segmentwise convexity on
arbitrary (possibly non-convex) subsets, and dense-to-uniform Pólya–Dini convergence for monotone
and antitone sequences on compact intervals:

1. **Segmentwise convexity on arbitrary subsets (`Convex.SegmentConvexOn`)**: a function
   `f : V → ℝ` is segmentwise convex on `s : Set V` when `f (a • x + b • y) ≤ a * f x + b * f y`
   holds for all `x, y ∈ s` and convex weights `a, b ≥ 0`, `a + b = 1` whose combination
   `a • x + b • y` lies in `s`. Unlike `ConvexOn`, `Convex.SegmentConvexOn` restricts to arbitrary
   subsets (`Convex.SegmentConvexOn.subset`) and is preserved by pointwise limits on `s`
   (`Convex.SegmentConvexOn.tendsto`), while coinciding with `ConvexOn ℝ s f` whenever `Convex ℝ s`
   (`Convex.segmentConvexOn_iff_convexOn`).
2. **Multivariate Rockafellar dense-to-uniform convergence**: if `f n : V → ℝ` are convex on an open
   convex set `E` in a finite-dimensional real normed space `V` and are pointwise bounded (or
   pointwise convergent) on a dense subset `D ⊆ E` (`E ⊆ closure D`), then around every `x₀ ∈ E` the
   sequence `f` is uniformly bounded and equi-Lipschitz on an open ball `Metric.ball x₀ r ⊆ E`
   (`ConvexOn.exists_ball_uniformBound_of_bdd_dense`,
   `ConvexOn.exists_ball_uniformBound_of_tendsto_dense`). Pointwise convergence on `D` therefore
   extends uniquely to pointwise convergence on all of `E` toward a continuous convex limit `g`
   (`ConvexOn.tendsto_of_tendsto_dense`), and upgrades via `FiniteDimConvergence` to uniform
   convergence on every compact subset `K ⊆ E` (`ConvexOn.tendstoUniformlyOn_of_isCompact`,
   `ConvexOn.tendstoLocallyUniformlyOn_of_tendsto_dense`).
3. **Dense-to-uniform convergence on compact intervals**: if `f n : ℝ → ℝ` are antitone (or
   monotone) on `[a, b]` (`a ≤ b`) and converge pointwise on a dense subset `S ⊆ [a, b]` containing
   both endpoints `a ∈ S` and `b ∈ S` to `g` continuous on `[a, b]`, then `f n → g` uniformly on
   `[a, b]` and `sSup ((fun y ↦ |f n y - g y|) '' Icc a b) → 0`
   (`AntitoneOn.tendstoUniformlyOn_Icc_of_dense`,
   `AntitoneOn.tendsto_sSup_abs_sub_Icc_of_dense`,
   `MonotoneOn.tendstoUniformlyOn_Icc_of_dense`,
   `MonotoneOn.tendsto_sSup_abs_sub_Icc_of_dense`).
4. **Planar witness and sharpness counterexamples**: quadratic-linear perturbations on
   `EuclideanSpace ℝ (Fin 2)` witness multivariate uniform convergence on compacta
   (`Convex.tendstoUniformlyOn_euclideanSpace_fin2_witness`); `(n + 1)⁻¹ * x ^ 2` on `ℝ` shows
   compactness cannot be dropped (`Convex.not_tendstoUniformlyOn_univ_inv_mul_sq_witness`); and
   `max 0 (1 - (n + 1) * x)` on `[0, 1]` with `S = Ioc 0 1` shows endpoint membership `a ∈ S` cannot
   be dropped (`Convex.not_tendstoUniformlyOn_Icc_missing_endpoint_witness`).

## Main declarations

* Segmentwise convexity: `Convex.SegmentConvexOn`, `Convex.segmentConvexOn_def`,
  `Convex.segmentConvexOn_iff`, `ConvexOn.segmentConvexOn`, `Convex.SegmentConvexOn.convexOn`,
  `Convex.segmentConvexOn_iff_convexOn`, `Convex.SegmentConvexOn.subset`,
  `Convex.SegmentConvexOn.congr`, `Convex.segmentConvexOn_const`, `Convex.SegmentConvexOn.add`,
  `Convex.SegmentConvexOn.smul`, `Convex.SegmentConvexOn.sup`,
  `Convex.SegmentConvexOn.of_eventually_tendsto`, `Convex.SegmentConvexOn.tendsto`
* Rockafellar convex convergence: `Convex.ball_subset_convexHull_of_dist_lt`,
  `ConvexOn.exists_ball_uniformBound_of_bdd_dense`,
  `ConvexOn.exists_ball_uniformBound_of_tendsto_dense`,
  `ConvexOn.tendsto_of_tendsto_dense`,
  `ConvexOn.tendstoUniformlyOn_of_isCompact`,
  `ConvexOn.tendstoLocallyUniformlyOn_of_tendsto_dense`
* Dense interval convergence: `MonotoneOn.tendstoUniformlyOn_Icc_of_dense`,
  `MonotoneOn.tendsto_sSup_abs_sub_Icc_of_dense`,
  `AntitoneOn.tendstoUniformlyOn_Icc_of_dense`,
  `AntitoneOn.tendsto_sSup_abs_sub_Icc_of_dense`
* Witnesses and counterexamples: `Convex.tendstoUniformlyOn_euclideanSpace_fin2_witness`,
  `Convex.not_tendstoUniformlyOn_univ_inv_mul_sq_witness`,
  `Convex.not_tendstoUniformlyOn_Icc_missing_endpoint_witness`

## References

* Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized
  posteriors*, arXiv:1907.09611 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology NNReal

/-! ### 1. Segmentwise convexity on arbitrary subsets -/

section SegmentConvexOn

namespace Convex

variable {V : Type*} [AddCommMonoid V] [SMul ℝ V]

/-- Segmentwise convexity of a real-valued function `f : V → ℝ` on an arbitrary (possibly
non-convex) subset `s : Set V`: for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`, if the convex
combination `a • x + b • y` belongs to `s`, then `f (a • x + b • y) ≤ a * f x + b * f y`. -/
def SegmentConvexOn (s : Set V) (f : V → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
    0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ s → f (a • x + b • y) ≤ a * f x + b * f y

theorem segmentConvexOn_def (s : Set V) (f : V → ℝ) :
    SegmentConvexOn s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ s → f (a • x + b • y) ≤ a * f x + b * f y := by
  rw [SegmentConvexOn]

@[simp, grind =]
theorem segmentConvexOn_iff (s : Set V) (f : V → ℝ) :
    SegmentConvexOn s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ s → f (a • x + b • y) ≤ a * f x + b * f y := by
  rw [SegmentConvexOn]

/-- On a convex set `s`, segmentwise convexity upgrades to `ConvexOn ℝ s f`. -/
theorem SegmentConvexOn.convexOn {s : Set V} {f : V → ℝ} (hf : SegmentConvexOn s f)
    (hs : Convex ℝ s) : ConvexOn ℝ s f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul] using hf hx hy ha hb hab (hs hx hy ha hb hab)⟩

/-- Segmentwise convexity restricts to any subset `s ⊆ t` without requiring `s` to be convex. -/
theorem SegmentConvexOn.subset {s t : Set V} {f : V → ℝ} (hf : SegmentConvexOn t f) (hst : s ⊆ t) :
    SegmentConvexOn s f :=
  fun _ hx _ hy _ _ ha hb hab hmem ↦ hf (hst hx) (hst hy) ha hb hab (hst hmem)

/-- Segmentwise convexity depends only on the values of `f` on `s`. -/
theorem SegmentConvexOn.congr {s : Set V} {f g : V → ℝ} (hf : SegmentConvexOn s f)
    (hfg : EqOn f g s) : SegmentConvexOn s g := by
  intro x hx y hy a b ha hb hab hmem
  rw [← hfg hmem, ← hfg hx, ← hfg hy]
  exact hf hx hy ha hb hab hmem

/-- Every constant function is segmentwise convex on any subset `s`. -/
theorem segmentConvexOn_const (s : Set V) (c : ℝ) : SegmentConvexOn s (fun _ ↦ c) := by
  intro _ _ _ _ a b _ _ hab _
  linarith [show a * c + b * c = (a + b) * c by ring, show (a + b) * c = c by rw [hab, one_mul]]

/-- Sum of two segmentwise convex functions on `s`. -/
theorem SegmentConvexOn.add {s : Set V} {f g : V → ℝ} (hf : SegmentConvexOn s f)
    (hg : SegmentConvexOn s g) : SegmentConvexOn s (fun x ↦ f x + g x) := by
  intro x hx y hy a b ha hb hab hmem
  linarith [hf hx hy ha hb hab hmem, hg hx hy ha hb hab hmem]

/-- Nonnegative scalar multiple of a segmentwise convex function on `s`. -/
theorem SegmentConvexOn.smul {s : Set V} {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : SegmentConvexOn s f) : SegmentConvexOn s (fun x ↦ c * f x) := by
  intro x hx y hy a b ha hb hab hmem
  have hle := mul_le_mul_of_nonneg_left (hf hx hy ha hb hab hmem) hc
  linarith [show c * (a * f x + b * f y) = a * (c * f x) + b * (c * f y) by ring]

/-- Pointwise maximum of two segmentwise convex functions on `s`. -/
theorem SegmentConvexOn.sup {s : Set V} {f g : V → ℝ} (hf : SegmentConvexOn s f)
    (hg : SegmentConvexOn s g) : SegmentConvexOn s (fun x ↦ max (f x) (g x)) := by
  intro x hx y hy a b ha hb hab hmem
  refine max_le ?_ ?_
  · calc f (a • x + b • y) ≤ a * f x + b * f y := hf hx hy ha hb hab hmem
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · calc g (a • x + b • y) ≤ a * g x + b * g y := hg hx hy ha hb hab hmem
      _ ≤ a * max (f x) (g x) + b * max (f y) (g y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Pointwise limit along a `NeBot` filter of eventually segmentwise convex functions on `s` is
segmentwise convex on `s`. -/
theorem SegmentConvexOn.of_eventually_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : Set V} {f : ι → V → ℝ} {g : V → ℝ}
    (hf : ∀ᶠ i in l, SegmentConvexOn s (f i))
    (hg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    SegmentConvexOn s g := by
  intro x hx y hy a b ha hb hab hmem
  have hlhs : Tendsto (fun i ↦ f i (a • x + b • y)) l (𝓝 (g (a • x + b • y))) := hg _ hmem
  have hrhs : Tendsto (fun i ↦ a * f i x + b * f i y) l (𝓝 (a * g x + b * g y)) :=
    ((hg x hx).const_mul a).add ((hg y hy).const_mul b)
  exact le_of_tendsto_of_tendsto hlhs hrhs (hf.mono fun _ hi ↦ hi hx hy ha hb hab hmem)

/-- Pointwise limit along a `NeBot` filter of segmentwise convex functions on `s` is segmentwise
convex on `s`. -/
theorem SegmentConvexOn.tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : Set V} {f : ι → V → ℝ} {g : V → ℝ}
    (hf : ∀ i, SegmentConvexOn s (f i))
    (hg : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    SegmentConvexOn s g :=
  SegmentConvexOn.of_eventually_tendsto (Eventually.of_forall hf) hg

end Convex

/-- Every function convex on `s` is segmentwise convex on `s`. -/
theorem ConvexOn.segmentConvexOn {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {s : Set V} {f : V → ℝ} (hf : ConvexOn ℝ s f) :
    Convex.SegmentConvexOn s f := by
  intro x hx y hy a b ha hb hab _
  simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab

/-- On a convex set `s`, `Convex.SegmentConvexOn s f` is equivalent to `ConvexOn ℝ s f`. -/
theorem Convex.segmentConvexOn_iff_convexOn {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {s : Set V} {f : V → ℝ} (hs : Convex ℝ s) :
    Convex.SegmentConvexOn s f ↔ ConvexOn ℝ s f :=
  ⟨fun hf ↦ hf.convexOn hs, ConvexOn.segmentConvexOn⟩

end SegmentConvexOn

/-! ### 2. Multivariate Rockafellar convergence on finite-dimensional spaces -/

namespace Convex

/-- **Simplex vertex perturbation via Hahn–Banach separation.** If a finite family `p : ι → V` in a
real normed space contains `ball x₀ ρ` (`0 < ρ`) inside `convexHull ℝ (range p)`, and `q : ι → V`
perturbs each vertex by `dist (q i) (p i) < ρ / 3`, then `ball x₀ (ρ / 3)` is contained in
`convexHull ℝ (range q)`. -/
theorem ball_subset_convexHull_of_dist_lt {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Finite ι] [Nonempty ι] {p q : ι → V} {x₀ : V} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ball x₀ ρ ⊆ convexHull ℝ (range p))
    (hq : ∀ i, dist (q i) (p i) < ρ / 3) :
    ball x₀ (ρ / 3) ⊆ convexHull ℝ (range q) := by
  intro z hz
  by_contra hz_not
  have hK_conv : Convex ℝ (convexHull ℝ (range q)) := convex_convexHull ℝ (range q)
  have hK_closed : IsClosed (convexHull ℝ (range q)) :=
    (finite_range q).isClosed_convexHull ℝ
  obtain ⟨φ, u, hφK, huz⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hz_not
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hqi₀ : q i₀ ∈ convexHull ℝ (range q) := subset_convexHull ℝ (range q) (mem_range_self i₀)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hlt : φ (q i₀) < φ z := (hφK (q i₀) hqi₀).trans huz
    simp [h0] at hlt
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  set M : ℝ := u + ‖φ‖ * (ρ / 3)
  have hp_le : range p ⊆ {w : V | φ w ≤ M} := by
    rintro _ ⟨i, rfl⟩
    have hqi : φ (q i) < u := hφK (q i) (subset_convexHull ℝ (range q) (mem_range_self i))
    have hpi_dist : ‖p i - q i‖ < ρ / 3 := by
      simpa only [dist_comm, dist_eq_norm] using hq i
    have hop : φ (p i - q i) ≤ ‖φ‖ * ‖p i - q i‖ :=
      (le_abs_self _).trans (φ.le_opNorm (p i - q i))
    have hsplit : φ (p i) = φ (q i) + φ (p i - q i) := by rw [← map_add, add_sub_cancel]
    have hmul : ‖φ‖ * ‖p i - q i‖ < ‖φ‖ * (ρ / 3) := mul_lt_mul_of_pos_left hpi_dist hφ_pos
    change φ (p i) ≤ u + ‖φ‖ * (ρ / 3)
    linarith
  have hH_conv : Convex ℝ {w : V | φ w ≤ M} := (convex_Iic M).linear_preimage φ.toLinearMap
  have hball_le : ∀ y ∈ ball x₀ ρ, φ y ≤ M :=
    fun y hy ↦ convexHull_min hp_le hH_conv (hp hy)
  have hz_dist : ‖z - x₀‖ < ρ / 3 := by simpa only [mem_ball, dist_eq_norm] using hz
  have hu_bound : u - φ x₀ < ‖φ‖ * (ρ / 3) := by
    have hop : φ (z - x₀) ≤ ‖φ‖ * ‖z - x₀‖ := (le_abs_self _).trans (φ.le_opNorm (z - x₀))
    have hmul : ‖φ‖ * ‖z - x₀‖ < ‖φ‖ * (ρ / 3) := mul_lt_mul_of_pos_left hz_dist hφ_pos
    have hsplit : φ z = φ x₀ + φ (z - x₀) := by rw [← map_add, add_sub_cancel]
    linarith
  have hunit : ∀ w : V, ‖w‖ ≤ 1 → φ w ≤ 5 / 6 * ‖φ‖ := by
    intro w hw
    have ht_pos : 0 < 4 / 5 * ρ := by positivity
    have hy_mem : x₀ + (4 / 5 * ρ) • w ∈ ball x₀ ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have htw : (4 / 5 * ρ) * ‖w‖ ≤ (4 / 5 * ρ) * 1 := mul_le_mul_of_nonneg_left hw ht_pos.le
      linarith
    have hy_le : φ (x₀ + (4 / 5 * ρ) • w) ≤ u + ‖φ‖ * (ρ / 3) := hball_le _ hy_mem
    rw [map_add, map_smul, smul_eq_mul] at hy_le
    have htw_le : (4 / 5 * ρ) * φ w ≤ 2 / 3 * ρ * ‖φ‖ := by linarith
    have hcancel : ρ * (4 / 5 * φ w) ≤ ρ * (2 / 3 * ‖φ‖) := by linarith
    have h45 : 4 / 5 * φ w ≤ 2 / 3 * ‖φ‖ := le_of_mul_le_mul_left hcancel hρ
    linarith
  have hop_contr : ‖φ‖ ≤ 5 / 6 * ‖φ‖ := by
    refine φ.opNorm_le_bound (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hn_pos : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hn_neg : ‖-(‖v‖⁻¹ • v)‖ ≤ 1 := by rwa [norm_neg]
      have h1 : ‖v‖⁻¹ * φ v ≤ 5 / 6 * ‖φ‖ := by
        simpa only [map_smul, smul_eq_mul] using hunit (‖v‖⁻¹ • v) hn_pos
      have h2 : -(‖v‖⁻¹ * φ v) ≤ 5 / 6 * ‖φ‖ := by
        simpa only [map_neg, map_smul, smul_eq_mul] using hunit (-(‖v‖⁻¹ • v)) hn_neg
      have habs : |φ v| ≤ 5 / 6 * ‖φ‖ * ‖v‖ := by
        rw [abs_le]
        constructor
        · have hm := mul_le_mul_of_nonneg_right h2 hv_pos.le
          have hc : -(‖v‖⁻¹ * φ v) * ‖v‖ = -φ v := by field_simp [hv_pos.ne']
          linarith
        · have hm := mul_le_mul_of_nonneg_right h1 hv_pos.le
          have hc : ‖v‖⁻¹ * φ v * ‖v‖ = φ v := by field_simp [hv_pos.ne']
          linarith
      simpa only [Real.norm_eq_abs] using habs
  linarith

end Convex

namespace ConvexOn

/-- Uniform convergence on a compact set for a pointwise convergent sequence of uniformly Lipschitz
maps into a metric space. -/
private lemma tendstoUniformlyOn_of_lipschitzOnWith_isCompact
    {V Y : Type*} [PseudoMetricSpace V] [PseudoMetricSpace Y]
    {K : Set V} {f : ℕ → V → Y} {g : V → Y} {L : ℝ≥0}
    (hK : IsCompact K) (hf_lip : ∀ n, LipschitzOnWith L (f n) K)
    (hg_lip : LipschitzOnWith L g K)
    (hfg : ∀ x ∈ K, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L1 : ℝ := (L : ℝ) + 1
  have hL1_pos : 0 < L1 := by positivity
  set δ : ℝ := ε / (3 * L1)
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun c (_ : c ∈ K) ↦ isOpen_ball (x := c) (ε := δ))
    (fun x hx ↦ mem_biUnion hx (mem_ball_self hδ))
  have hpts : ∀ᶠ n in atTop, ∀ c ∈ t, dist (g c) (f n c) < ε / 3 := by
    have hfin : ∀ᶠ n in atTop, ∀ c ∈ ht_fin.toFinset, dist (g c) (f n c) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c hc
      have hcK : c ∈ K := ht_sub (ht_fin.mem_toFinset.mp hc)
      filter_upwards [Metric.tendsto_nhds.mp (hfg c hcK) (ε / 3) (by positivity)] with n hn
      rwa [dist_comm]
    filter_upwards [hfin] with n hn c hc
    exact hn c (ht_fin.mem_toFinset.mpr hc)
  filter_upwards [hpts] with n hpt x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hcK : c ∈ K := ht_sub hct
  have hdist_xc : dist x c < δ := mem_ball.mp hxc
  have hLδ : (L : ℝ) * dist x c < ε / 3 := by
    have hle : (L : ℝ) * dist x c ≤ L1 * dist x c :=
      mul_le_mul_of_nonneg_right (by simp [L1]) dist_nonneg
    have hlt : L1 * dist x c < L1 * δ := mul_lt_mul_of_pos_left hdist_xc hL1_pos
    have heq : L1 * δ = ε / 3 := by
      simp only [δ]
      field_simp [hL1_pos.ne']
    linarith
  have hg_step : dist (g x) (g c) ≤ (L : ℝ) * dist x c := hg_lip.dist_le_mul x hx c hcK
  have hf_step : dist (f n c) (f n x) ≤ (L : ℝ) * dist x c := by
    simpa only [dist_comm c x] using (hf_lip n).dist_le_mul c hcK x hx
  have htri1 := dist_triangle (g x) (g c) (f n c)
  have htri2 := dist_triangle (g x) (f n c) (f n x)
  linarith [hpt c hct]

/-- **Multivariate Rockafellar local boundedness and equi-Lipschitz bound (pointwise bounded on
dense subset).** Let `E` be an open subset of a finite-dimensional real normed space `V`, let
`D ⊆ E` satisfy `E ⊆ closure D`, and let `f n : V → ℝ` be convex on `E` for every `n : ℕ`. If
`n ↦ f n x` is bounded in `ℝ` for every `x ∈ D`, then for every `x₀ ∈ E` there exist `r > 0`,
`M : ℝ`, and `L : ℝ≥0` such that `ball x₀ r ⊆ E`, `|f n x| ≤ M` for all `n` and `x ∈ ball x₀ r`,
and every `f n` is `L`-Lipschitz on `ball x₀ r`. -/
theorem exists_ball_uniformBound_of_bdd_dense
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E D : Set V} {f : ℕ → V → ℝ}
    (hE : IsOpen E) (hDE : D ⊆ E) (hdense : E ⊆ closure D)
    (hf : ∀ n, ConvexOn ℝ E (f n))
    (hbdd : ∀ x ∈ D, ∃ C : ℝ, ∀ n, |f n x| ≤ C)
    {x₀ : V} (hx₀ : x₀ ∈ E) :
    ∃ (r : ℝ) (M : ℝ) (L : ℝ≥0), 0 < r ∧ ball x₀ r ⊆ E ∧
      (∀ n, ∀ x ∈ ball x₀ r, |f n x| ≤ M) ∧
      ∀ n, LipschitzOnWith L (f n) (ball x₀ r) := by
  have hE_conv : Convex ℝ E := (hf 0).1
  obtain ⟨p, hx₀_int, hpE⟩ := exists_mem_interior_convexHull_affineBasis (hE.mem_nhds hx₀)
  obtain ⟨ρ, hρ, hball_p⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀_int)
  replace hball_p : ball x₀ ρ ⊆ convexHull ℝ (range p) := hball_p.trans interior_subset
  have hq_ex : ∀ i, ∃ y ∈ D, dist y (p i) < ρ / 3 := fun i ↦ by
    have hpi_E : p i ∈ E := hpE (subset_convexHull ℝ (range p) (mem_range_self i))
    obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp (hdense hpi_E) (ρ / 3) (by positivity)
    exact ⟨y, hyD, by rwa [dist_comm]⟩
  choose q hqD hq_dist using hq_ex
  set r₁ : ℝ := ρ / 3
  have hr₁ : 0 < r₁ := by positivity
  have hq_hull_E : convexHull ℝ (range q) ⊆ E :=
    convexHull_min (range_subset_iff.mpr fun i ↦ hDE (hqD i)) hE_conv
  have hball_q : ball x₀ r₁ ⊆ convexHull ℝ (range q) :=
    Convex.ball_subset_convexHull_of_dist_lt hρ hball_p hq_dist
  have hball_r₁_E : ball x₀ r₁ ⊆ E := hball_q.trans hq_hull_E
  choose Cq hCq using fun i ↦ hbdd (q i) (hqD i)
  set M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Cq i|)
  have hM₁_nn : 0 ≤ M₁ :=
    (abs_nonneg (Cq 0)).trans (Finset.le_sup'_of_le _ (Finset.mem_univ 0) le_rfl)
  have hf_upper : ∀ n, ∀ y ∈ ball x₀ r₁, f n y ≤ M₁ := by
    intro n y hy
    have hq_sub : range q ⊆ {z : V | z ∈ E ∧ f n z ≤ M₁} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨hDE (hqD i), ?_⟩
      calc f n (q i) ≤ |f n (q i)| := le_abs_self _
        _ ≤ Cq i := hCq i n
        _ ≤ |Cq i| := le_abs_self _
        _ ≤ M₁ := Finset.le_sup'_of_le _ (Finset.mem_univ i) le_rfl
    have hsub_conv : Convex ℝ {z : V | z ∈ E ∧ f n z ≤ M₁} := by
      intro u hu v hv a b ha hb hab
      refine ⟨hE_conv hu.1 hv.1 ha hb hab, ?_⟩
      have hfn := (hf n).2 hu.1 hv.1 ha hb hab
      simp only [smul_eq_mul] at hfn
      calc f n (a • u + b • v) ≤ a * f n u + b * f n v := hfn
        _ ≤ a * M₁ + b * M₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = (a + b) * M₁ := by ring
        _ = M₁ := by rw [hab, one_mul]
    exact (convexHull_min hq_sub hsub_conv (hball_q hy)).2
  set r₂ : ℝ := r₁ / 3
  have hr₂_eq : r₂ = r₁ / 3 := rfl
  have hr₂ : 0 < r₂ := by positivity
  obtain ⟨c, hcD, hc_dist⟩ := Metric.mem_closure_iff.mp (hdense hx₀) r₂ hr₂
  have hc_norm : ‖c - x₀‖ < r₂ := by rwa [dist_comm, dist_eq_norm] at hc_dist
  obtain ⟨Cc, hCc⟩ := hbdd c hcD
  set M : ℝ := M₁ + 2 * |Cc|
  have hM_eq : M = M₁ + 2 * |Cc| := rfl
  have hf_abs : ∀ n, ∀ y ∈ ball x₀ r₂, |f n y| ≤ M := by
    intro n y hy
    have hy_r₁ : y ∈ ball x₀ r₁ := ball_subset_ball (by linarith : r₂ ≤ r₁) hy
    have hup : f n y ≤ M := (hf_upper n y hy_r₁).trans (by linarith [abs_nonneg Cc])
    set y' : V := (2 : ℝ) • c - y
    have hy'_r₁ : y' ∈ ball x₀ r₁ := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have hdecomp : y' - x₀ = (2 : ℝ) • (c - x₀) - (y - x₀) := by module
      rw [hdecomp]
      calc ‖(2 : ℝ) • (c - x₀) - (y - x₀)‖
          ≤ ‖(2 : ℝ) • (c - x₀)‖ + ‖y - x₀‖ := norm_sub_le _ _
        _ = 2 * ‖c - x₀‖ + ‖y - x₀‖ := by rw [norm_smul, Real.norm_ofNat]
        _ < 2 * r₂ + r₂ := by linarith
        _ = r₁ := by rw [hr₂_eq]; ring
    have hy'_up : f n y' ≤ M₁ := hf_upper n y' hy'_r₁
    have hmid := (hf n).2 (hball_r₁_E hy_r₁) (hball_r₁_E hy'_r₁)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hc_eq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' = c := by
      simp only [y']
      module
    rw [hc_eq] at hmid
    simp only [smul_eq_mul] at hmid
    have hc_lo : -|Cc| ≤ f n c := by
      have h1 : -Cc ≤ f n c := (abs_le.mp (hCc n)).1
      linarith [le_abs_self Cc]
    exact abs_le.mpr ⟨by linarith, hup⟩
  set r : ℝ := r₂ / 2
  have hr_eq : r = r₂ / 2 := rfl
  have hr : 0 < r := half_pos hr₂
  have hr_sub : r₂ - r = r := by rw [hr_eq]; ring
  have hball_r_r₂ : ball x₀ r ⊆ ball x₀ r₂ := ball_subset_ball (by linarith)
  have hball_r₂_E : ball x₀ r₂ ⊆ E :=
    (ball_subset_ball (by linarith : r₂ ≤ r₁)).trans hball_r₁_E
  refine ⟨r, M, (2 * M / r).toNNReal, hr, hball_r_r₂.trans hball_r₂_E,
    fun n x hx ↦ hf_abs n x (hball_r_r₂ hx), fun n ↦ ?_⟩
  have hlip := ((hf n).subset hball_r₂_E (convex_ball x₀ r₂)).lipschitzOnWith_of_abs_le hr
    fun a ha ↦ hf_abs n a (mem_ball.mpr ha)
  rwa [hr_sub] at hlip

/-- **Multivariate Rockafellar local boundedness and equi-Lipschitz bound (pointwise convergent on
dense subset).** If `f n : V → ℝ` are convex on an open set `E` in a finite-dimensional real normed
space `V` and converge in `ℝ` at every point of a dense subset `D ⊆ E` (`E ⊆ closure D`), then for
every `x₀ ∈ E` there exist `r > 0`, `M : ℝ`, and `L : ℝ≥0` such that `ball x₀ r ⊆ E`,
`|f n x| ≤ M` on `ball x₀ r`, and every `f n` is `L`-Lipschitz on `ball x₀ r`. -/
theorem exists_ball_uniformBound_of_tendsto_dense
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E D : Set V} {f : ℕ → V → ℝ}
    (hE : IsOpen E) (hDE : D ⊆ E) (hdense : E ⊆ closure D)
    (hf : ∀ n, ConvexOn ℝ E (f n))
    (hlim : ∀ x ∈ D, ∃ y : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 y))
    {x₀ : V} (hx₀ : x₀ ∈ E) :
    ∃ (r : ℝ) (M : ℝ) (L : ℝ≥0), 0 < r ∧ ball x₀ r ⊆ E ∧
      (∀ n, ∀ x ∈ ball x₀ r, |f n x| ≤ M) ∧
      ∀ n, LipschitzOnWith L (f n) (ball x₀ r) := by
  refine exists_ball_uniformBound_of_bdd_dense hE hDE hdense hf (fun x hx ↦ ?_) hx₀
  obtain ⟨y, hy⟩ := hlim x hx
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hy)
  exact ⟨C, fun n ↦ by simpa only [Real.norm_eq_abs] using hC (f n x) (mem_range_self n)⟩

/-- **Multivariate Rockafellar dense-to-everywhere convergence and uniqueness.** Let `E` be an open
convex subset of a finite-dimensional real normed space `V`, and let `D ⊆ E` satisfy
`E ⊆ closure D`. If `f n : V → ℝ` are convex on `E` and converge pointwise on `D` to `g₀ : V → ℝ`,
then there exists `g : V → ℝ` convex and continuous on `E` such that `f n x → g x` for every
`x ∈ E` and `g x = g₀ x` for every `x ∈ D`; moreover any function `g' : V → ℝ` continuous on `E`
agreeing with `g₀` on `D` equals `g` throughout `E`. -/
theorem tendsto_of_tendsto_dense
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E D : Set V} {f : ℕ → V → ℝ} {g₀ : V → ℝ}
    (hE : IsOpen E) (hDE : D ⊆ E) (hdense : E ⊆ closure D)
    (hf : ∀ n, ConvexOn ℝ E (f n))
    (hfg₀ : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g₀ x))) :
    ∃ g : V → ℝ,
      ConvexOn ℝ E g ∧
      ContinuousOn g E ∧
      (∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      (∀ x ∈ D, g x = g₀ x) ∧
      ∀ g' : V → ℝ, ContinuousOn g' E → (∀ x ∈ D, g' x = g₀ x) → ∀ x ∈ E, g' x = g x := by
  classical
  have hex : ∀ x ∈ E, ∃ y : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 y) := by
    intro x hx
    suffices CauchySeq (fun n ↦ f n x) from cauchySeq_tendsto_of_complete this
    obtain ⟨r, _, L, hr, _, _, hlip⟩ :=
      exists_ball_uniformBound_of_tendsto_dense hE hDE hdense hf
        (fun z hz ↦ ⟨g₀ z, hfg₀ z hz⟩) hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set L1 : ℝ := (L : ℝ) + 1
    have hL1_pos : 0 < L1 := by positivity
    set δ : ℝ := min r (ε / (3 * L1))
    have hδ : 0 < δ := lt_min hr (by positivity)
    obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.mp (hdense hx) δ hδ
    have hd_ball : d ∈ ball x r :=
      mem_ball.mpr ((dist_comm d x).trans_lt (hdx.trans_le (min_le_left _ _)))
    have hx_ball : x ∈ ball x r := mem_ball_self hr
    have hdx_eps : (L : ℝ) * dist x d < ε / 3 := by
      have hd_lt : dist x d < ε / (3 * L1) := hdx.trans_le (min_le_right _ _)
      have hle : (L : ℝ) * dist x d ≤ L1 * dist x d :=
        mul_le_mul_of_nonneg_right (by simp [L1]) dist_nonneg
      have hlt : L1 * dist x d < L1 * (ε / (3 * L1)) := mul_lt_mul_of_pos_left hd_lt hL1_pos
      have heq : L1 * (ε / (3 * L1)) = ε / 3 := by field_simp [hL1_pos.ne']
      linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hfg₀ d hdD).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_step : dist (f m x) (f m d) ≤ (L : ℝ) * dist x d :=
      (hlip m).dist_le_mul x hx_ball d hd_ball
    have hn_step : dist (f n d) (f n x) ≤ (L : ℝ) * dist x d := by
      simpa only [dist_comm d x] using (hlip n).dist_le_mul d hd_ball x hx_ball
    have hmd_nd : dist (f m d) (f n d) < ε / 3 := hN m hm n hn
    have htri1 := dist_triangle (f m x) (f m d) (f n d)
    have htri2 := dist_triangle (f m x) (f n d) (f n x)
    linarith
  let g : V → ℝ := fun x ↦ if hx : x ∈ E then (hex x hx).choose else g₀ x
  have hpt : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x hx
    simpa only [g, hx, ↓reduceDIte] using (hex x hx).choose_spec
  have hgD : ∀ x ∈ D, g x = g₀ x :=
    fun x hx ↦ tendsto_nhds_unique (hpt x (hDE hx)) (hfg₀ x hx)
  have hg_conv : ConvexOn ℝ E g := TauCeti.convexOn_of_tendsto (Eventually.of_forall hf) hpt
  have hg_cont : ContinuousOn g E := hg_conv.continuousOn hE
  refine ⟨g, hg_conv, hg_cont, hpt, hgD, fun g' hg'_cont hg'D x hx ↦ ?_⟩
  have heqD : EqOn g' g D := fun z hz ↦ (hg'D z hz).trans (hgD z hz).symm
  exact heqD.of_subset_closure hg'_cont hg_cont hDE hdense hx

/-- **Multivariate Rockafellar uniform convergence on compacta.** If `f n : V → ℝ` are convex on an
open subset `E` of a finite-dimensional real normed space `V` and converge pointwise on `E` to `g`,
then `g` is convex and continuous on `E`, and `f` converges uniformly to `g` on every compact
subset `K ⊆ E`. -/
theorem tendstoUniformlyOn_of_isCompact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (hE : IsOpen E) (hf : ∀ n, ConvexOn ℝ E (f n))
    (hfg : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ConvexOn ℝ E g ∧ ContinuousOn g E ∧
      ∀ ⦃K : Set V⦄, IsCompact K → K ⊆ E → TendstoUniformlyOn f g atTop K := by
  have hg_conv : ConvexOn ℝ E g := TauCeti.convexOn_of_tendsto (Eventually.of_forall hf) hfg
  have hloc : TendstoLocallyUniformlyOn f g atTop E :=
    tendstoLocallyUniformlyOn_of_tendsto hE (Eventually.of_forall hf) hfg
  exact ⟨hg_conv, hg_conv.continuousOn hE,
    fun K hK hKE ↦ (tendstoLocallyUniformlyOn_iff_forall_isCompact hE).mp hloc K hKE hK⟩

/-- **Dense-to-uniform Rockafellar convergence for a known continuous limit.** If `f n : V → ℝ` are
convex on an open set `E` in a finite-dimensional real normed space `V`, `g : V → ℝ` is continuous
on `E`, and `f n → g` pointwise on a dense subset `D ⊆ E` (`E ⊆ closure D`), then `g` is convex on
`E`, `f` converges locally uniformly to `g` on `E`, and `f` converges uniformly to `g` on every
compact subset `K ⊆ E`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto_dense
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E D : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (hE : IsOpen E) (hDE : D ⊆ E) (hdense : E ⊆ closure D)
    (hf : ∀ n, ConvexOn ℝ E (f n)) (hg : ContinuousOn g E)
    (hfg : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ConvexOn ℝ E g ∧ TendstoLocallyUniformlyOn f g atTop E ∧
      ∀ ⦃K : Set V⦄, IsCompact K → K ⊆ E → TendstoUniformlyOn f g atTop K := by
  obtain ⟨g₁, _, _, hpt₁, _, huniq⟩ := tendsto_of_tendsto_dense hE hDE hdense hf hfg
  have hpt : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x hx
    rw [huniq g hg (fun z _ ↦ rfl) x hx]
    exact hpt₁ x hx
  obtain ⟨hg_conv, _, hcpt⟩ := tendstoUniformlyOn_of_isCompact hE hf hpt
  exact ⟨hg_conv, tendstoLocallyUniformlyOn_of_tendsto hE (Eventually.of_forall hf) hpt, hcpt⟩

end ConvexOn

/-! ### 3. Dense-to-uniform convergence for monotone and antitone sequences on `[a, b]` -/

section MonotoneAntitoneInterval

/-- Discrete intermediate bracketing: for any `M ≥ 1` and `s : Fin (M + 1) → ℝ` with
`s 0 ≤ x ≤ s (Fin.last M)`, some adjacent pair `(s j.castSucc, s j.succ)` brackets `x`. -/
private lemma exists_fin_castSucc_le_and_le_succ :
    ∀ {M : ℕ} (_ : 1 ≤ M) (s : Fin (M + 1) → ℝ) {x : ℝ},
      s 0 ≤ x → x ≤ s (Fin.last M) → ∃ j : Fin M, s j.castSucc ≤ x ∧ x ≤ s j.succ
  | 0, hM, _, _, _, _ => absurd hM (by decide)
  | 1, _, _, _, hx0, hx1 => ⟨⟨0, zero_lt_one⟩, hx0, hx1⟩
  | m + 2, _, s, x, hx0, hxl => by
      rcases le_total x (s (Fin.last (m + 1)).castSucc) with hle | hge
      · obtain ⟨j, hj1, hj2⟩ :=
          exists_fin_castSucc_le_and_le_succ (Nat.succ_pos m) (fun k ↦ s k.castSucc) hx0 hle
        refine ⟨j.castSucc, hj1, ?_⟩
        simpa only [Fin.castSucc_succ] using hj2
      · exact ⟨Fin.last (m + 1), hge, hxl⟩

/-- **Dense-to-uniform convergence for monotone sequences on `[a, b]`.** If `g : ℝ → ℝ` is
continuous on `[a, b]` (`a ≤ b`), each `f n` is monotone on `[a, b]`, `S ⊆ [a, b]` satisfies
`[a, b] ⊆ closure S` with `a ∈ S` and `b ∈ S`, and `f n y → g y` for every `y ∈ S`, then `f`
converges uniformly to `g` on `[a, b]`. -/
theorem MonotoneOn.tendstoUniformlyOn_Icc_of_dense
    {a b : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ n, MonotoneOn (f n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) :
    TendstoUniformlyOn f g atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases hab.eq_or_lt with rfl | hlt
  · filter_upwards [Metric.tendsto_nhds.mp (hlim a ha) ε hε] with n hn x hx
    have hxa : x = a := le_antisymm hx.2 hx.1
    rw [hxa, dist_comm]
    exact hn
  have hunif : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 3) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (b - a) / δ)
  set M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hM_pos
  have h3h_lt : 3 * h < δ := by
    have hm' : 3 * (b - a) / δ < (M : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    have hmul : 3 * (b - a) < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hm'
    have hdiv : (3 * (b - a)) / (M : ℝ) < δ := (div_lt_iff₀ hM_pos).mpr (by linarith)
    linarith [show 3 * h = (3 * (b - a)) / (M : ℝ) by simp only [h]; ring]
  set t : Fin (M + 1) → ℝ := fun k ↦ a + (k : ℝ) * h
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Icc a b := by
    intro k
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    refine ⟨by simp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val, hh_pos.le], ?_⟩
    simp only [t]
    have hmul : (k : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
    have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hM_pos.ne'
    linarith
  have hs_ex : ∀ k : Fin (M + 1),
      ∃ y ∈ S, |y - t k| < h / 2 ∧ (k = 0 → y = a) ∧ (k = Fin.last M → y = b) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨a, ha, ?_, fun _ ↦ rfl, fun h0last ↦ ?_⟩
      · simp [t, half_pos hh_pos]
      · exact absurd (congrArg Fin.val h0last) (by simp [M])
    · by_cases hkl : k = Fin.last M
      · subst hkl
        have hlast_eq : t (Fin.last M) = b := by
          simp only [t, Fin.val_last, h]
          rw [mul_div_cancel₀ (b - a) hM_pos.ne']
          ring
        exact ⟨b, hb, by rw [hlast_eq, sub_self, abs_zero]; exact half_pos hh_pos,
          fun hlast0 ↦ absurd hlast0 hk0, fun _ ↦ rfl⟩
      · obtain ⟨y, hyS, hyd⟩ :=
          Metric.mem_closure_iff.mp (hdense (ht_mem k)) (h / 2) (half_pos hh_pos)
        exact ⟨y, hyS, by rwa [dist_comm, Real.dist_eq] at hyd,
          fun h0 ↦ absurd h0 hk0, fun hl ↦ absurd hl hkl⟩
  choose s hsS hs_dist hs_zero hs_last using hs_ex
  have hs_Icc : ∀ k : Fin (M + 1), s k ∈ Icc a b := fun k ↦ hS (hsS k)
  have hs_step : ∀ j : Fin M, s j.succ - s j.castSucc < δ := by
    intro j
    have ht_diff : t j.succ - t j.castSucc = h := by
      simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hd1 := (abs_lt.mp (hs_dist j.castSucc)).1
    have hd2 := (abs_lt.mp (hs_dist j.succ)).2
    linarith
  have hgrid : ∀ᶠ n in atTop, ∀ k : Fin (M + 1), |f n (s k) - g (s k)| < ε / 3 := by
    rw [eventually_all]
    intro k
    filter_upwards [Metric.tendsto_nhds.mp (hlim (s k) (hsS k)) (ε / 3) (by positivity)] with n hn
    simpa only [Real.dist_eq] using hn
  filter_upwards [hgrid] with n hpt x hx
  have hx0 : s 0 ≤ x := by rw [hs_zero 0 rfl]; exact hx.1
  have hxl : x ≤ s (Fin.last M) := by rw [hs_last (Fin.last M) rfl]; exact hx.2
  obtain ⟨j, hj1, hj2⟩ := exists_fin_castSucc_le_and_le_succ (Nat.succ_pos m) s hx0 hxl
  have hstep_j : s j.succ - s j.castSucc < δ := hs_step j
  have hg_left : |g x - g (s j.castSucc)| < ε / 3 := by
    have hd : dist x (s j.castSucc) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj1)]
      linarith
    simpa only [Real.dist_eq] using hδ_bound x hx (s j.castSucc) (hs_Icc j.castSucc) hd
  have hg_right : |g (s j.succ) - g x| < ε / 3 := by
    have hd : dist (s j.succ) x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj2)]
      linarith
    simpa only [Real.dist_eq] using hδ_bound (s j.succ) (hs_Icc j.succ) x hx hd
  have hf_lo : f n (s j.castSucc) ≤ f n x := (hf n) (hs_Icc j.castSucc) hx hj1
  have hf_hi : f n x ≤ f n (s j.succ) := (hf n) hx (hs_Icc j.succ) hj2
  have hp1 := abs_lt.mp (hpt j.castSucc)
  have hp2 := abs_lt.mp (hpt j.succ)
  have hgl := abs_lt.mp hg_left
  have hgr := abs_lt.mp hg_right
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Supremum-norm dense-to-uniform convergence for monotone sequences on `[a, b]`.** Under the
hypotheses of `MonotoneOn.tendstoUniformlyOn_Icc_of_dense`, every error image
`(fun y ↦ |f n y - g y|) '' Icc a b` is bounded above and its supremum converges to `0`. -/
theorem MonotoneOn.tendsto_sSup_abs_sub_Icc_of_dense
    {a b : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ n, MonotoneOn (f n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) :
    (∀ n, BddAbove ((fun y ↦ |f n y - g y|) '' Icc a b)) ∧
      Tendsto (fun n ↦ sSup ((fun y ↦ |f n y - g y|) '' Icc a b)) atTop (𝓝 0) := by
  have hunif : TendstoUniformlyOn f g atTop (Icc a b) :=
    MonotoneOn.tendstoUniformlyOn_Icc_of_dense hab hg hf hS hdense ha hb hlim
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hbdd : ∀ n, BddAbove ((fun y ↦ |f n y - g y|) '' Icc a b) := by
    intro n
    refine ⟨max |f n a| |f n b| + Mg, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hf_lo : f n a ≤ f n y := (hf n) (left_mem_Icc.mpr hab) hy hy.1
    have hf_hi : f n y ≤ f n b := (hf n) hy (right_mem_Icc.mpr hab) hy.2
    have hfy_abs : |f n y| ≤ max |f n a| |f n b| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (f n a)).trans hf_lo)
      · exact hf_hi.trans ((le_abs_self (f n b)).trans (le_max_right _ _))
    have hgy_abs : |g y| ≤ Mg := by simpa only [Real.norm_eq_abs] using hMg y hy
    calc |f n y - g y| ≤ |f n y| + |g y| := abs_sub _ _
      _ ≤ max |f n a| |f n b| + Mg := add_le_add hfy_abs hgy_abs
  refine ⟨hbdd, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
  have hsup_nn : 0 ≤ sSup ((fun y ↦ |f n y - g y|) '' Icc a b) :=
    (abs_nonneg (f n a - g a)).trans
      (le_csSup (hbdd n) ⟨a, left_mem_Icc.mpr hab, rfl⟩)
  have hsup_le : sSup ((fun y ↦ |f n y - g y|) '' Icc a b) ≤ ε / 2 := by
    refine csSup_le ⟨|f n a - g a|, a, left_mem_Icc.mpr hab, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyd : |g y - f n y| < ε / 2 := by simpa only [Real.dist_eq] using hn y hy
    rw [abs_sub_comm] at hyd
    exact hyd.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- **Dense-to-uniform convergence for antitone sequences on `[a, b]`.** If `g : ℝ → ℝ` is
continuous on `[a, b]` (`a ≤ b`), each `f n` is antitone on `[a, b]`, `S ⊆ [a, b]` satisfies
`[a, b] ⊆ closure S` with `a ∈ S` and `b ∈ S`, and `f n y → g y` for every `y ∈ S`, then `f`
converges uniformly to `g` on `[a, b]`. -/
theorem AntitoneOn.tendstoUniformlyOn_Icc_of_dense
    {a b : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ n, AntitoneOn (f n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) :
    TendstoUniformlyOn f g atTop (Icc a b) := by
  have hneg : TendstoUniformlyOn (fun n y ↦ -f n y) (fun y ↦ -g y) atTop (Icc a b) :=
    MonotoneOn.tendstoUniformlyOn_Icc_of_dense hab hg.neg (fun n ↦ (hf n).neg)
      hS hdense ha hb (fun y hy ↦ (hlim y hy).neg)
  rw [Metric.tendstoUniformlyOn_iff] at hneg ⊢
  intro ε hε
  filter_upwards [hneg ε hε] with n hn x hx
  simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hn x hx

/-- **Supremum-norm dense-to-uniform convergence for antitone sequences on `[a, b]`.** Under the
hypotheses of `AntitoneOn.tendstoUniformlyOn_Icc_of_dense`, every error image
`(fun y ↦ |f n y - g y|) '' Icc a b` is bounded above and its supremum converges to `0`. -/
theorem AntitoneOn.tendsto_sSup_abs_sub_Icc_of_dense
    {a b : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ n, AntitoneOn (f n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y))) :
    (∀ n, BddAbove ((fun y ↦ |f n y - g y|) '' Icc a b)) ∧
      Tendsto (fun n ↦ sSup ((fun y ↦ |f n y - g y|) '' Icc a b)) atTop (𝓝 0) := by
  have hneg := MonotoneOn.tendsto_sSup_abs_sub_Icc_of_dense (g := fun y ↦ -g y)
    (f := fun n y ↦ -f n y) hab hg.neg (fun n ↦ (hf n).neg) hS hdense ha hb
    (fun y hy ↦ (hlim y hy).neg)
  have heq : ∀ n, ((fun y ↦ |-f n y - -g y|) '' Icc a b) = ((fun y ↦ |f n y - g y|) '' Icc a b) :=
    fun n ↦ image_congr fun y _ ↦ by rw [neg_sub_neg, abs_sub_comm]
  exact ⟨fun n ↦ heq n ▸ hneg.1 n, hneg.2.congr fun n ↦ congrArg sSup (heq n)⟩

end MonotoneAntitoneInterval

/-! ### 4. Positive and negative sharpness witnesses -/

namespace Convex

/-- **Planar Euclidean positive witness.** On `EuclideanSpace ℝ (Fin 2)`, the quadratic-linear
perturbations `f n x = ‖x‖ ^ 2 + (n + 1 : ℝ)⁻¹ * (x 0 + x 1)` are globally convex and converge
locally uniformly on `univ` (and uniformly on every compact `K`) to the continuous convex limit
`g x = ‖x‖ ^ 2`. -/
theorem tendstoUniformlyOn_euclideanSpace_fin2_witness :
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n x ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ * (x 0 + x 1)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    (∀ n, ConvexOn ℝ univ (f n)) ∧
      ConvexOn ℝ univ g ∧
      Continuous g ∧
      TendstoLocallyUniformlyOn f g atTop univ ∧
      ∀ ⦃K : Set (EuclideanSpace ℝ (Fin 2))⦄, IsCompact K → TendstoUniformlyOn f g atTop K := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n x ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ * (x 0 + x 1)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hid : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, one_mul] at hid
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hlin_conv : ∀ n : ℕ,
      ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((n : ℝ) + 1)⁻¹ * (x 0 + x 1)) := by
    intro n
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hf_conv : ∀ n, ConvexOn ℝ univ (f n) := fun n ↦ hg_conv.add (hlin_conv n)
  have hpt : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    intro x _
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hterm : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (x 0 + x 1)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv.mul_const (x 0 + x 1)
    simpa only [f, g, add_zero] using tendsto_const_nhds.add hterm
  obtain ⟨_, hg_cont, hcpt⟩ := ConvexOn.tendstoUniformlyOn_of_isCompact isOpen_univ hf_conv hpt
  exact ⟨hf_conv, hg_conv, continuousOn_univ.mp hg_cont,
    ConvexOn.tendstoLocallyUniformlyOn_of_tendsto isOpen_univ (Eventually.of_forall hf_conv) hpt,
    fun K hK ↦ hcpt hK (subset_univ K)⟩

/-- **Sharpness of compactness in Rockafellar's theorem.** On `ℝ`, the convex functions
`f n x = (n + 1 : ℝ)⁻¹ * x ^ 2` converge pointwise everywhere (and uniformly on every compact
subset of `ℝ`) to `0`, yet fail to converge uniformly on `univ`. -/
theorem not_tendstoUniformlyOn_univ_inv_mul_sq_witness :
    let f : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1)⁻¹ * x ^ 2
    (∀ n, ConvexOn ℝ univ (f n)) ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      (∀ ⦃K : Set ℝ⦄, IsCompact K → TendstoUniformlyOn f (fun _ ↦ 0) atTop K) ∧
      ¬ TendstoUniformlyOn f (fun _ ↦ 0) atTop univ := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1)⁻¹ * x ^ 2
  have hsq_conv : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hid : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 := by ring
    rw [hab, one_mul] at hid
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hf_conv : ∀ n, ConvexOn ℝ univ (f n) := by
    intro n
    simpa only [f, Pi.smul_apply, smul_eq_mul] using
      hsq_conv.smul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)
  have hpt : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    intro x
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [f, zero_mul] using hinv.mul_const (x ^ 2)
  obtain ⟨_, _, hcpt⟩ :=
    ConvexOn.tendstoUniformlyOn_of_isCompact isOpen_univ hf_conv (fun x _ ↦ hpt x)
  refine ⟨hf_conv, hpt, fun K hK ↦ hcpt hK (subset_univ K), fun hunif ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one)
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hval : ((N : ℝ) + 1)⁻¹ * ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := by
    field_simp [hpos.ne']
  have hlt := hN N le_rfl ((N : ℝ) + 1) (mem_univ _)
  simp only [Real.dist_eq, zero_sub, abs_neg, hval, abs_of_pos hpos] at hlt
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- **Sharpness of endpoint membership in dense monotone/antitone interval convergence.** On
`[0, 1]` with `S = Ioc 0 1`, `S ⊆ Icc 0 1`, `Icc 0 1 ⊆ closure S`, and `1 ∈ S` (missing only
`0 ∈ S`), the functions `f n x = max 0 (1 - (n + 1 : ℝ) * x)` are both antitone and convex on
`[0, 1]` and converge pointwise on `S` to the continuous zero function `0`, yet fail to converge
uniformly to `0` on `S` or on `[0, 1]`. -/
theorem not_tendstoUniformlyOn_Icc_missing_endpoint_witness :
    let f : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * x)
    let S : Set ℝ := Ioc 0 1
    S ⊆ Icc 0 1 ∧
      Icc 0 1 ⊆ closure S ∧
      (1 : ℝ) ∈ S ∧
      (0 : ℝ) ∉ S ∧
      (∀ n, AntitoneOn (f n) (Icc 0 1)) ∧
      (∀ n, ConvexOn ℝ (Icc 0 1) (f n)) ∧
      (∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 0)) ∧
      (∀ n, f n 0 = 1) ∧
      ¬ TendstoUniformlyOn f (fun _ ↦ 0) atTop S ∧
      ¬ TendstoUniformlyOn f (fun _ ↦ 0) atTop (Icc 0 1) := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * x)
  let S : Set ℝ := Ioc 0 1
  have hS_sub : S ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hS_dense : Icc 0 1 ⊆ closure S := by
    rw [closure_Ioc (zero_ne_one' ℝ)]
  have hf_anti : ∀ n, AntitoneOn (f n) (Icc 0 1) := by
    intro n x _ y _ hxy
    refine max_le_max le_rfl ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    nlinarith
  have hf_conv : ∀ n, ConvexOn ℝ (Icc 0 1) (f n) := by
    intro n
    have h0 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun _ ↦ (0 : ℝ)) := convexOn_const 0 (convex_Icc 0 1)
    have h1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x ↦ 1 - ((n : ℝ) + 1) * x) :=
      ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by
        simp only [smul_eq_mul]
        linarith [show a * (1 - ((n : ℝ) + 1) * x) + b * (1 - ((n : ℝ) + 1) * y) =
          (a + b) - ((n : ℝ) + 1) * (a * x + b * y) by ring]⟩
    exact h0.sup h1
  have hpt : ∀ y ∈ S, Tendsto (fun n ↦ f n y) atTop (𝓝 0) := by
    intro y hy
    have hy_pos : 0 < y := hy.1
    obtain ⟨N, hN⟩ := exists_nat_gt (y⁻¹)
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hny : 1 ≤ ((n : ℝ) + 1) * y := by
      have hgt : y⁻¹ < (n : ℝ) + 1 :=
        hN.trans (by linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
      have hm := mul_lt_mul_of_pos_right hgt hy_pos
      rw [inv_mul_cancel₀ hy_pos.ne'] at hm
      exact hm.le
    exact (max_eq_left (by linarith : 1 - ((n : ℝ) + 1) * y ≤ 0)).symm
  have hf0 : ∀ n, f n 0 = 1 := fun n ↦ by simp [f]
  have hnot_S : ¬ TendstoUniformlyOn f (fun _ ↦ 0) atTop S := by
    intro hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by positivity))
    set xN : ℝ := (2 * ((N : ℝ) + 1))⁻¹
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hxN_mem : xN ∈ S := by
      refine ⟨by positivity, ?_⟩
      exact inv_le_one_of_one_le₀ (by linarith)
    have hfxN : f N xN = 1 / 2 := by
      simp only [f, xN]
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      have hcalc : 1 - ((N : ℝ) + 1) * (2 * ((N : ℝ) + 1))⁻¹ = 1 / 2 := by
        field_simp [hne]
        ring
      rw [hcalc]
      exact max_eq_right (by positivity)
    have hlt := hN N le_rfl xN hxN_mem
    simp only [Real.dist_eq, zero_sub, abs_neg, hfxN, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      at hlt
    linarith
  have hnot_Icc : ¬ TendstoUniformlyOn f (fun _ ↦ 0) atTop (Icc 0 1) :=
    fun hunif ↦ hnot_S (hunif.mono hS_sub)
  exact ⟨hS_sub, hS_dense, right_mem_Ioc.mpr zero_lt_one, fun h0 ↦ h0.1.false,
    hf_anti, hf_conv, hpt, hf0, hnot_S, hnot_Icc⟩

end Convex
