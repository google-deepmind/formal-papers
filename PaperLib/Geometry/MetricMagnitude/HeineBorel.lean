module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Heine–Borel Metric Spaces and Hyperbolic Tangent Bounds

This module collects the foundational Heine–Borel (`ProperSpace`) properties of metric spaces
and their hyperspaces of nonempty compact subsets, together with the elementary hyperbolic
tangent inequalities needed for metric magnitude on `ℝ`.

## Main declarations

* `Metric.properSpace_iff_isCompact_of_isClosed_isBounded` — a pseudometric space is proper if and
  only if every closed bounded subset is compact.
* `Metric.completeSpace_of_properSpace` — every proper pseudometric space is complete.
* `Metric.existsUnique_continuous_extension_of_dense` — a real-valued map on a dense subset `D` of
  a proper metric space admits a unique continuous extension to the whole space if and only if its
  restriction to every bounded subset of `D` is uniformly continuous.
* `Metric.mem_cthickening_iff_infDist_le` and `Metric.setOf_infDist_le_eq_cthickening` —
  characterization of closed thickenings `Metric.cthickening r K` of radius `r ≥ 0` in terms of
  `Metric.infDist`.
* `Metric.isCompact_cthickening` — every closed thickening of a nonempty compact set in a proper
  pseudometric space is compact.
* `Metric.subset_cthickening_of_hausdorffDist_le`, `Metric.hausdorffDist_le_of_subset_cthickening`,
  `TopologicalSpace.NonemptyCompacts.subset_cthickening_of_dist_le`, and
  `TopologicalSpace.NonemptyCompacts.dist_le_of_subset_cthickening` — comparison between the
  Hausdorff distance and inclusion into closed thickenings.
* `TopologicalSpace.NonemptyCompacts.instProperSpaceNonemptyCompacts` — the hyperspace of nonempty
  compact subsets of a proper metric space, equipped with the Hausdorff metric, is proper.
* `Real.tanh_div_ge_one_sub_tanh_sq`, `Real.tanh_add_le`,
  `Real.one_sub_tanh_sq_le_secant`, and `Real.tanh_sq_le_tanh` — monotonicity, subadditivity, and
  secant-tangent inequalities for `Real.tanh`.
-/

@[expose] public section

open Set Filter
open scoped Topology Uniformity

namespace Metric

section HeineBorel

/-- A pseudometric space is proper (`ProperSpace`) if and only if every closed bounded subset is
compact. -/
theorem properSpace_iff_isCompact_of_isClosed_isBounded {M : Type*} [PseudoMetricSpace M] :
    ProperSpace M ↔ ∀ s : Set M, IsClosed s → Bornology.IsBounded s → IsCompact s :=
  ⟨fun _ _ hc hb ↦ isCompact_of_isClosed_isBounded hc hb,
    fun h ↦ ⟨fun x r ↦ h (closedBall x r) isClosed_closedBall isBounded_closedBall⟩⟩

/-- Every proper pseudometric space is complete. -/
theorem completeSpace_of_properSpace {M : Type*} [PseudoMetricSpace M] [ProperSpace M] :
    CompleteSpace M :=
  inferInstance

/-- A real-valued function on a dense subset `D` of a proper metric space has a unique continuous
extension to the whole space if and only if its restriction to every bounded subset of `D` is
uniformly continuous. -/
theorem existsUnique_continuous_extension_of_dense {M : Type*} [MetricSpace M] [ProperSpace M]
    {D : Set M} (hD : Dense D) (f : ↥D → ℝ) :
    (∃! g : M → ℝ, Continuous g ∧ ∀ x : ↥D, g x = f x) ↔
      ∀ B : Set ↥D, Bornology.IsBounded B → UniformContinuous (B.domRestrict f) := by
  constructor
  · rintro ⟨g, ⟨hg, hgf⟩, _⟩ B hB
    rw [← uniformContinuousOn_iff_restrict]
    have hB_img : Bornology.IsBounded ((↑) '' B : Set M) := by
      rcases isBounded_iff.mp hB with ⟨C, hC⟩
      refine isBounded_iff.mpr ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hC hx hy
    have huc : UniformContinuousOn g ((↑) '' B) :=
      (hB_img.isCompact_closure.uniformContinuousOn_of_continuous hg.continuousOn).mono
        subset_closure
    have hcomp : UniformContinuousOn (g ∘ ((↑) : ↥D → M)) B :=
      huc.comp (isUniformInducing_val D).uniformContinuous.uniformContinuousOn
        (mapsTo_image _ B)
    exact hcomp.congr fun x _ ↦ hgf x
  · intro hf
    let g : M → ℝ := hD.extend f
    have hcauchy : ∀ b : M, Cauchy (map f (comap ((↑) : ↥D → M) (𝓝 b))) := by
      intro b
      let F : Filter ↥D := comap ((↑) : ↥D → M) (𝓝 b)
      have hb_ne : F.NeBot := hD.isDenseInducing_val.comap_nhds_neBot b
      have hF_le : F ×ˢ F ≤ 𝓤 ↥D := by
        rw [← (isUniformInducing_val D).comap_uniformity]
        refine map_le_iff_le_comap.mp ?_
        calc map (Prod.map ((↑) : ↥D → M) (↑)) (F ×ˢ F)
            = map ((↑) : ↥D → M) F ×ˢ map ((↑) : ↥D → M) F :=
                Filter.prod_map_map_eq.symm
          _ ≤ 𝓝 b ×ˢ 𝓝 b := Filter.prod_mono Filter.map_comap_le Filter.map_comap_le
          _ ≤ 𝓤 M := cauchy_nhds.2
      let B : Set ↥D := ((↑) : ↥D → M) ⁻¹' ball b 1
      have hB_bdd : Bornology.IsBounded B := by
        refine isBounded_iff.mpr ⟨2, fun x hx y hy ↦ ?_⟩
        change dist (x : M) b < 1 at hx
        change dist (y : M) b < 1 at hy
        calc dist x y = dist (x : M) (y : M) := rfl
          _ ≤ dist (x : M) b + dist (y : M) b := dist_triangle_right _ _ _
          _ ≤ 1 + 1 := add_le_add hx.le hy.le
          _ = 2 := by norm_num
      have hB_mem : B ∈ F := preimage_mem_comap (ball_mem_nhds b zero_lt_one)
      have huc : UniformContinuousOn f B :=
        uniformContinuousOn_iff_restrict.mpr (hf B hB_bdd)
      refine ⟨hb_ne.map f, ?_⟩
      rw [Filter.prod_map_map_eq]
      exact huc.mono_left (le_inf hF_le (le_principal_iff.mpr (prod_mem_prod hB_mem hB_mem)))
    have hg_cont : Continuous g :=
      hD.isDenseInducing_val.continuous_extend_of_cauchy hcauchy
    have hg_eq : ∀ x : ↥D, g x = f x := by
      intro x
      have huc : UniformContinuousOn f (closedBall x 1) :=
        uniformContinuousOn_iff_restrict.mpr (hf (closedBall x 1) isBounded_closedBall)
      exact hD.extend_eq_at (huc.continuousOn.continuousAt (closedBall_mem_nhds x zero_lt_one))
    refine ⟨g, ⟨hg_cont, hg_eq⟩, fun g' ⟨hg'_cont, hg'_eq⟩ ↦ ?_⟩
    exact (hD.extend_unique hg'_eq hg'_cont).symm

/-- For a nonempty set `s` and `0 ≤ r`, membership in `Metric.cthickening r s` is equivalent to
`Metric.infDist x s ≤ r`. -/
theorem mem_cthickening_iff_infDist_le {M : Type*} [PseudoMetricSpace M] {s : Set M}
    (hs : s.Nonempty) {r : ℝ} (hr : 0 ≤ r) {x : M} :
    x ∈ cthickening r s ↔ infDist x s ≤ r := by
  rw [mem_cthickening_iff, infDist, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hs) hr]

/-- For a nonempty compact set `K` and `0 ≤ r`, `{x : M | Metric.infDist x K ≤ r}` coincides
with the closed thickening `Metric.cthickening r K`. -/
theorem setOf_infDist_le_eq_cthickening {M : Type*} [PseudoMetricSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) {r : ℝ} (hr : 0 ≤ r) :
    {x : M | infDist x (K : Set M) ≤ r} = cthickening r (K : Set M) := by
  ext x
  exact (mem_cthickening_iff_infDist_le K.nonempty hr).symm

/-- In a proper pseudometric space, every closed thickening of a nonempty compact set is compact. -/
theorem isCompact_cthickening {M : Type*} [PseudoMetricSpace M] [ProperSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) (r : ℝ) :
    IsCompact (cthickening r (K : Set M)) :=
  K.isCompact.cthickening

/-- If two nonempty bounded sets `s` and `t` have Hausdorff distance at most `r`, then `s` is
contained in the closed `r`-thickening of `t`. -/
theorem subset_cthickening_of_hausdorffDist_le {M : Type*} [PseudoMetricSpace M] {s t : Set M}
    (hs : s.Nonempty) (ht : t.Nonempty) (hbs : Bornology.IsBounded s)
    (hbt : Bornology.IsBounded t) {r : ℝ} (h : hausdorffDist s t ≤ r) :
    s ⊆ cthickening r t := by
  intro x hx
  have hfin : hausdorffEDist s t ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht hbs hbt
  rw [mem_cthickening_iff]
  calc infEDist x t ≤ hausdorffEDist s t := infEDist_le_hausdorffEDist_of_mem hx
    _ = ENNReal.ofReal (hausdorffDist s t) := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal h

/-- If `0 ≤ r` and each of `s` and `t` is contained in the closed `r`-thickening of the other,
then their Hausdorff distance is at most `r`. -/
theorem hausdorffDist_le_of_subset_cthickening {M : Type*} [PseudoMetricSpace M] {s t : Set M}
    {r : ℝ} (hr : 0 ≤ r) (hst : s ⊆ cthickening r t) (hts : t ⊆ cthickening r s) :
    hausdorffDist s t ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hausdorffDist_empty'] using hr
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa [hausdorffDist_empty] using hr
  refine hausdorffDist_le_of_infDist hr ?_ ?_
  · intro x hx
    exact (mem_cthickening_iff_infDist_le ht hr).mp (hst hx)
  · intro x hx
    exact (mem_cthickening_iff_infDist_le hs hr).mp (hts hx)

end HeineBorel

end Metric

namespace TopologicalSpace.NonemptyCompacts

open Metric

/-- If `dist K L ≤ r` in `NonemptyCompacts M`, then `(K : Set M) ⊆ Metric.cthickening r L`. -/
theorem subset_cthickening_of_dist_le {M : Type*} [MetricSpace M]
    {K L : NonemptyCompacts M} {r : ℝ} (h : dist K L ≤ r) :
    (K : Set M) ⊆ cthickening r (L : Set M) := by
  rw [dist_eq] at h
  exact subset_cthickening_of_hausdorffDist_le K.nonempty L.nonempty K.isCompact.isBounded
    L.isCompact.isBounded h

/-- If `0 ≤ r` and two nonempty compact sets each lie in the closed `r`-thickening of the other,
then their Hausdorff distance in `NonemptyCompacts M` is at most `r`. -/
theorem dist_le_of_subset_cthickening {M : Type*} [MetricSpace M]
    {K L : NonemptyCompacts M} {r : ℝ} (hr : 0 ≤ r)
    (hKL : (K : Set M) ⊆ cthickening r (L : Set M))
    (hLK : (L : Set M) ⊆ cthickening r (K : Set M)) :
    dist K L ≤ r := by
  rw [dist_eq]
  exact hausdorffDist_le_of_subset_cthickening hr hKL hLK

/-- The hyperspace `TopologicalSpace.NonemptyCompacts M` of a proper metric space, equipped with
the Hausdorff metric, is itself a proper metric space. -/
instance instProperSpaceNonemptyCompacts {M : Type*} [MetricSpace M] [ProperSpace M] :
    ProperSpace (NonemptyCompacts M) where
  isCompact_closedBall K r := by
    have hC : IsCompact (cthickening r (K : Set M)) := isCompact_cthickening K r
    have hsub : closedBall K r ⊆ {L : NonemptyCompacts M | (L : Set M) ⊆ cthickening r K} :=
      fun _ hL ↦ subset_cthickening_of_dist_le hL
    have htb : TotallyBounded (closedBall K r) :=
      (totallyBounded_subsets_of_totallyBounded hC.totallyBounded).subset hsub
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closedBall.isComplete⟩

end TopologicalSpace.NonemptyCompacts

namespace Real

/-- For `x > 0`, `1 - Real.tanh x ^ 2 ≤ Real.tanh x / x`. -/
theorem tanh_div_ge_one_sub_tanh_sq {x : ℝ} (hx : 0 < x) :
    1 - tanh x ^ 2 ≤ tanh x / x := by
  have hsinh : 2 * x ≤ sinh (2 * x) := self_le_sinh_iff.mpr (by linarith)
  rw [sinh_two_mul] at hsinh
  have hcosh_pos : 0 < cosh x := cosh_pos x
  have hx_le : x ≤ sinh x * cosh x := by linarith
  rw [one_sub_tanh_sq, tanh_eq_sinh_div_cosh]
  rw [div_div, div_le_div_iff₀ (pow_pos hcosh_pos 2) (mul_pos hcosh_pos hx)]
  calc 1 * (cosh x * x) = x * cosh x := by ring
    _ ≤ (sinh x * cosh x) * cosh x := mul_le_mul_of_nonneg_right hx_le hcosh_pos.le
    _ = sinh x * cosh x ^ 2 := by ring

/-- Subadditivity of `Real.tanh` on `[0, ∞)`:
`Real.tanh (x + y) ≤ Real.tanh x + Real.tanh y`. -/
theorem tanh_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tanh (x + y) ≤ tanh x + tanh y := by
  rw [tanh_add]
  have htx : 0 ≤ tanh x := tanh_nonneg_iff.mpr hx
  have hty : 0 ≤ tanh y := tanh_nonneg_iff.mpr hy
  exact div_le_self (add_nonneg htx hty) (le_add_of_nonneg_right (mul_nonneg htx hty))

/-- Secant-tangent inequality for `Real.tanh` on `[0, ∞)`: if `0 < r` and `r ≤ u`, then
`1 - Real.tanh u ^ 2 ≤ (Real.tanh u - Real.tanh (u - r)) / r`. -/
theorem one_sub_tanh_sq_le_secant {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) :
    1 - tanh u ^ 2 ≤ (tanh u - tanh (u - r)) / r := by
  have hlt : u - r < u := sub_lt_self u hr
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope tanh (fun t ↦ 1 / cosh t ^ 2) hlt
    continuous_tanh.continuousOn (fun t _ ↦ hasDerivAt_tanh t)
  have hcu_sub : u - (u - r) = r := sub_sub_cancel u r
  rw [hcu_sub] at hc
  rw [← hc, one_sub_tanh_sq]
  have hc_nonneg : 0 ≤ c := le_trans (sub_nonneg.mpr hru) hc_mem.1.le
  have hcu_le : c ≤ u := hc_mem.2.le
  have hcosh_le : cosh c ≤ cosh u := by
    rw [cosh_le_cosh, abs_of_nonneg hc_nonneg, abs_of_nonneg (le_trans hr.le hru)]
    exact hcu_le
  have hcosh_sq_le : cosh c ^ 2 ≤ cosh u ^ 2 := by
    nlinarith [cosh_pos c, cosh_pos u]
  exact one_div_le_one_div_of_le (pow_pos (cosh_pos c) 2) hcosh_sq_le

/-- For `x ≥ 0`, `Real.tanh x ^ 2 ≤ Real.tanh x`. -/
theorem tanh_sq_le_tanh {x : ℝ} (hx : 0 ≤ x) : tanh x ^ 2 ≤ tanh x := by
  have h0 : 0 ≤ tanh x := tanh_nonneg_iff.mpr hx
  have h1 : tanh x ≤ 1 := (tanh_lt_one x).le
  nlinarith

end Real
