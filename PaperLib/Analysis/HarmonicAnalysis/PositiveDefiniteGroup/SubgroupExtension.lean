/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.CompactConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Subgroup Zero-Extensions and Normalized Indicator Autocorrelations

This module develops zero-extensions of functions from additive subgroups and normalized indicator
autocorrelations on locally compact abelian (LCA) groups:

1. **Zero-extension from an additive subgroup (`PaperLib.AddSubgroup.extendZero`)**: algebraic API,
   continuity on open subgroups, support inclusion under closed subgroups, Haar measure and
   regularity on open subgroups (`PaperLib.AddSubgroup.isAddHaarMeasure_comap`,
   `PaperLib.AddSubgroup.regular_comap`), and Bochner integrability and integral transfer
   (`PaperLib.AddSubgroup.integrable_extendZero_iff`, `PaperLib.AddSubgroup.integral_extendZero`).
2. **Hewitt--Ross Theorem 32.43(a) (`PaperLib.IsPositiveDefiniteSub.extendZero_iff`)**: a
   complex-valued function on an additive subgroup is positive definite if and only if its
   zero-extension to the ambient additive commutative group is positive definite.
3. **Normalized indicator autocorrelations (`PaperLib.MeasureTheory.normIndicatorSelfConv`)**:
   bounds `0 ≤ normIndicatorSelfConv μ U g ≤ 1`, value `1` at `0`, continuity, support inside
   `closure (U - U)`, integrability and total integral `(μ U).toReal`, and positive definiteness
   (`PaperLib.MeasureTheory.isPositiveDefiniteSub_normIndicatorSelfConv`).

## Main declarations

* `PaperLib.AddSubgroup.extendZero`, `PaperLib.AddSubgroup.continuous_extendZero_iff`,
  `PaperLib.AddSubgroup.tsupport_extendZero_subset`, `PaperLib.AddSubgroup.isAddHaarMeasure_comap`,
  `PaperLib.AddSubgroup.regular_comap`, `PaperLib.AddSubgroup.integrable_extendZero_iff`,
  `PaperLib.AddSubgroup.integral_extendZero`.
* `PaperLib.IsPositiveDefiniteSub.extendZero_iff`, `PaperLib.IsPositiveDefiniteSub.extendZero`.
* `PaperLib.MeasureTheory.normIndicatorSelfConv`,
  `PaperLib.MeasureTheory.continuous_normIndicatorSelfConv`,
  `PaperLib.MeasureTheory.integrable_normIndicatorSelfConv`,
  `PaperLib.MeasureTheory.integral_normIndicatorSelfConv`,
  `PaperLib.MeasureTheory.isPositiveDefiniteSub_normIndicatorSelfConv`.

## References

* Mita Dimpho Ramabulana, *On the Existence of an Extremal Function for the Delsarte Extremal
  Problem*, arXiv:2407.04410 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal Pointwise Topology

/-! ### 1. Zero-extension from an additive subgroup -/

namespace PaperLib.AddSubgroup

section Basic

variable {G R : Type*} [AddGroup G]

/-- Extend a function `f : H → R` on an additive subgroup `H ≤ G` to `G` by setting it to `0`
outside `H`. -/
noncomputable def extendZero [Zero R] (H : AddSubgroup G) (f : H → R) (g : G) : R := by
  classical exact if hg : g ∈ H then f ⟨g, hg⟩ else 0

/-- Function-level unfolding of `PaperLib.AddSubgroup.extendZero`. -/
theorem extendZero_def [Zero R] (H : AddSubgroup G) (f : H → R) :
    extendZero H f = fun g ↦ by classical exact if hg : g ∈ H then f ⟨g, hg⟩ else 0 := by
  ext g; rw [extendZero]

/-- Evaluation of `PaperLib.AddSubgroup.extendZero` at an element of `H`. -/
@[simp, grind =]
theorem extendZero_apply_of_mem [Zero R] {H : AddSubgroup G} {f : H → R} {g : G} (hg : g ∈ H) :
    extendZero H f g = f ⟨g, hg⟩ := by
  rw [extendZero_def]; simp [hg]

/-- Evaluation of `PaperLib.AddSubgroup.extendZero` at a subtype element of `H`. -/
theorem extendZero_apply_coe [Zero R] (H : AddSubgroup G) (f : H → R) (h : H) :
    extendZero H f h = f h :=
  extendZero_apply_of_mem h.property

/-- Evaluation of `PaperLib.AddSubgroup.extendZero` at an element outside `H`. -/
@[simp, grind =]
theorem extendZero_apply_of_notMem [Zero R] {H : AddSubgroup G} {f : H → R} {g : G} (hg : g ∉ H) :
    extendZero H f g = 0 := by
  rw [extendZero_def]; simp [hg]

/-- Restricting `extendZero H f` back to `H` recovers `f`. -/
@[simp]
theorem extendZero_comp_val [Zero R] (H : AddSubgroup G) (f : H → R) :
    extendZero H f ∘ Subtype.val = f := by ext h; simp

/-- The zero-extension of the zero function is zero. -/
@[simp]
theorem extendZero_zero [Zero R] (H : AddSubgroup G) : extendZero H (0 : H → R) = 0 := by
  ext g; by_cases hg : g ∈ H <;> simp [hg]

/-- Zero-extension commutes with pointwise addition. -/
theorem extendZero_add [AddZeroClass R] (H : AddSubgroup G) (f₁ f₂ : H → R) :
    extendZero H (f₁ + f₂) = extendZero H f₁ + extendZero H f₂ := by
  ext g; by_cases hg : g ∈ H <;> simp [hg]

/-- Zero-extension commutes with pointwise negation. -/
theorem extendZero_neg [AddGroup R] (H : AddSubgroup G) (f : H → R) :
    extendZero H (-f) = -extendZero H f := by ext g; by_cases hg : g ∈ H <;> simp [hg]

/-- Zero-extension commutes with scalar multiplication by a zero-preserving action. -/
theorem extendZero_smul {M : Type*} [Zero R] [SMulZeroClass M R] (H : AddSubgroup G) (c : M)
    (f : H → R) : extendZero H (c • f) = c • extendZero H f := by
  ext g; by_cases hg : g ∈ H <;> simp [hg]

end Basic

section Topology

/-- If `H` is an open additive subgroup of a topological additive group `G`, then the
zero-extension of any continuous function `f : H → R` is continuous on `G`. -/
theorem continuous_extendZero {G R : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [TopologicalSpace R] [Zero R] {H : AddSubgroup G}
    (hH : IsOpen (H : Set G)) {f : H → R} (hf : Continuous f) :
    Continuous (extendZero H f) := by
  rw [continuous_iff_continuousAt]; intro g
  by_cases hg : g ∈ H
  · have hsub : ContinuousAt (extendZero H f ∘ Subtype.val) ⟨g, hg⟩ := by
      rw [extendZero_comp_val]; exact hf.continuousAt
    exact (hH.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨g, hg⟩)).mp hsub
  · exact (continuousAt_const (y := (0 : R))).congr
      (Filter.eventuallyEq_of_mem ((H.isClosed_of_isOpen hH).isOpen_compl.mem_nhds hg)
        fun x hx ↦ (extendZero_apply_of_notMem hx).symm)

/-- On an open additive subgroup `H` of a topological additive group `G`, `extendZero H f` is
continuous if and only if `f` is continuous. -/
theorem continuous_extendZero_iff {G R : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [TopologicalSpace R] [Zero R] {H : AddSubgroup G}
    (hH : IsOpen (H : Set G)) (f : H → R) : Continuous (extendZero H f) ↔ Continuous f :=
  ⟨fun hf ↦ by rw [← extendZero_comp_val H f]; exact hf.comp continuous_subtypeVal,
    continuous_extendZero hH⟩

/-- If `H ≤ G` is a closed additive subgroup and `tsupport f ⊆ {h : H | (h : G) ∈ Ω}`, then
`tsupport (extendZero H f) ⊆ Ω`. -/
theorem tsupport_extendZero_subset {G R : Type*} [AddGroup G] [TopologicalSpace G]
    [Zero R] {H : AddSubgroup G} (hH : IsClosed (H : Set G)) {f : H → R}
    {Ω : Set G} (hf : tsupport f ⊆ {h : H | (h : G) ∈ Ω}) :
    tsupport (extendZero H f) ⊆ Ω := by
  have hsupp : Function.support (extendZero H f) ⊆ Subtype.val '' (tsupport f) := by
    intro g hg; by_cases hgH : g ∈ H
    · exact ⟨⟨g, hgH⟩, subset_tsupport f (by simpa [Function.mem_support, hgH] using hg), rfl⟩
    · exact False.elim (hg (extendZero_apply_of_notMem hgH))
  refine (closure_minimal hsupp
    (hH.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)).trans ?_
  rintro _ ⟨h, hh, rfl⟩; exact hf hh

end Topology

section Measure

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Pulling back a Haar measure `μ` on `G` along the inclusion of an open additive subgroup `H`
yields a Haar measure on `H`. -/
theorem isAddHaarMeasure_comap [IsTopologicalAddGroup G] [MeasurableAdd G] (μ : Measure G)
    [μ.IsAddHaarMeasure] {H : AddSubgroup G} (hH : IsOpen (H : Set G)) :
    (μ.comap (Subtype.val : H → G)).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.comap (mH := inferInstance) μ (f := H.subtype)
    hH.isOpenEmbedding_subtypeVal

/-- Pulling back a regular measure `μ` on `G` along the inclusion of an open additive subgroup `H`
yields a regular measure on `H`. -/
theorem regular_comap (μ : Measure G) [μ.Regular] {H : AddSubgroup G} (hH : IsOpen (H : Set G)) :
    (μ.comap (Subtype.val : H → G)).Regular := by
  have hemb := hH.isOpenEmbedding_subtypeVal
  exact
    { lt_top_of_isCompact := (IsFiniteMeasureOnCompacts.comap' μ hemb.continuous
        hemb.measurableEmbedding).lt_top_of_isCompact
      outerRegular := (Measure.OuterRegular.comap' μ hemb.continuous
        hemb.measurableEmbedding).outerRegular
      innerRegular := (Measure.Regular.innerRegular (μ := μ)).comap hemb.measurableEmbedding
        (fun _ hU ↦ hemb.isOpenMap _ hU)
        (fun _ hKrange hK ↦ hemb.isInducing.isCompact_preimage' hK hKrange) }

/-- For an open additive subgroup `H ≤ G`, `extendZero H f` is `μ`-integrable if and only if `f`
is `(μ.comap (Subtype.val : H → G))`-integrable. -/
theorem integrable_extendZero_iff {μ : Measure G} {H : AddSubgroup G} (hH : IsOpen (H : Set G))
    {E : Type*} [NormedAddCommGroup E] (f : H → E) :
    Integrable (extendZero H f) μ ↔ Integrable f (μ.comap (Subtype.val : H → G)) := by
  have hemb := hH.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap : Measure.map (Subtype.val : H → G) (μ.comap (Subtype.val : H → G)) =
      μ.restrict (H : Set G) := by
    ext s hs
    calc Measure.map (Subtype.val : H → G) (μ.comap (Subtype.val : H → G)) s
        = μ.comap (Subtype.val : H → G) (Subtype.val ⁻¹' s) :=
          Measure.map_apply hemb.measurable hs
      _ = μ (Subtype.val '' (Subtype.val ⁻¹' s)) := hemb.comap_apply μ (Subtype.val ⁻¹' s)
      _ = μ (s ∩ (H : Set G)) := by rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
      _ = (μ.restrict (H : Set G)) s := (Measure.restrict_apply hs).symm
  have hind : extendZero H f = (H : Set G).indicator (extendZero H f) := by
    ext g; by_cases hg : g ∈ H <;> simp [hg]
  rw [hind, integrable_indicator_iff hH.measurableSet]
  change Integrable (extendZero H f) (μ.restrict (H : Set G)) ↔ _
  rw [← hmap]
  refine (hemb.integrable_map_iff (g := extendZero H f)).trans ?_
  exact integrable_congr (ae_of_all _ fun h ↦ extendZero_apply_coe H f h)

/-- For an open additive subgroup `H ≤ G`, the Bochner integral of `extendZero H f` with respect
to `μ` equals the Bochner integral of `f` with respect to `μ.comap (Subtype.val : H → G)`. -/
theorem integral_extendZero {μ : Measure G} {H : AddSubgroup G} (hH : IsOpen (H : Set G))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : H → E) :
    ∫ g, extendZero H f g ∂μ = ∫ h : H, f h ∂(μ.comap (Subtype.val : H → G)) := by
  have hind : extendZero H f = (H : Set G).indicator (extendZero H f) := by
    ext g; by_cases hg : g ∈ H <;> simp [hg]
  conv_lhs => rw [hind, integral_indicator hH.measurableSet]
  rw [← MeasureTheory.integral_subtype_comap hH.measurableSet (extendZero H f)]
  congr 1 with h; exact extendZero_apply_coe H f h

end Measure

end PaperLib.AddSubgroup

/-! ### 2. Hewitt--Ross Theorem 32.43(a) -/

namespace PaperLib.IsPositiveDefiniteSub

/-- **Hewitt--Ross Theorem 32.43(a).** A function `f : H → ℂ` on an additive subgroup `H` of an
additive commutative group `G` is positive definite if and only if its zero-extension
`PaperLib.AddSubgroup.extendZero H f : G → ℂ` is positive definite. -/
theorem extendZero_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (f : H → ℂ) :
    TauCeti.IsPositiveDefiniteSub (PaperLib.AddSubgroup.extendZero H f) ↔
      TauCeti.IsPositiveDefiniteSub f := by
  classical
  constructor
  · intro hF
    refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
    have heq (i j : Fin n) :
        PaperLib.AddSubgroup.extendZero H f ((v i : G) - (v j : G)) = f (v i - v j) :=
      PaperLib.AddSubgroup.extendZero_apply_coe H f (v i - v j)
    simpa only [heq] using
      TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hF n c fun i ↦ (v i : G)
  · intro hf
    refine TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
    let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
    let S : Finset (G ⧸ H) := Finset.univ.image fun i : Fin n ↦ π (v i)
    let I : G ⧸ H → Finset (Fin n) := fun q ↦ Finset.univ.filter fun i : Fin n ↦ π (v i) = q
    have hpart (φ : Fin n → ℂ) : ∑ i : Fin n, φ i = ∑ q ∈ S, ∑ i ∈ I q, φ i := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin n ↦ π (v i)) (t := S)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rw [hpart]
    have hsplit :
        (∑ q ∈ S, ∑ i ∈ I q, ∑ j : Fin n,
          c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j)) =
        ∑ q ∈ S, ∑ r ∈ S, ∑ i ∈ I q, ∑ j ∈ I r,
          c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j) :=
      Finset.sum_congr rfl fun q _ ↦
        (Finset.sum_congr rfl fun i _ ↦
          hpart fun j ↦
            c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j)).trans
          Finset.sum_comm
    rw [hsplit]
    have hdiag (q : G ⧸ H) (hq : q ∈ S) :
        (∑ r ∈ S, ∑ i ∈ I q, ∑ j ∈ I r,
          c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j)) =
          ∑ i ∈ I q, ∑ j ∈ I q,
            c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j) := by
      refine Finset.sum_eq_single q (fun r _ hrq ↦ ?_) (fun hq' ↦ False.elim (hq' hq))
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hnotMem : v i - v j ∉ H := fun hmem ↦ hrq <| by
        have hq0 : π (v i - v j) = 0 := (QuotientAddGroup.eq_zero_iff (v i - v j)).mpr hmem
        rw [map_sub, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, sub_eq_zero] at hq0
        exact hq0.symm
      simp [hnotMem]
    rw [Finset.sum_congr rfl hdiag]
    refine Finset.sum_nonneg fun q hq ↦ ?_
    have hne : (I q).Nonempty := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hq
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let i₀ : Fin n := hne.choose
    have hi₀q : π (v i₀) = q := (Finset.mem_filter.mp hne.choose_spec).2
    let w : Fin n → H := fun i ↦ if hi : v i - v i₀ ∈ H then ⟨v i - v i₀, hi⟩ else 0
    have hw_sub {i j : Fin n} (hi : i ∈ I q) (hj : j ∈ I q) :
        ((w i - w j : H) : G) = v i - v j := by
      have hi_mem : v i - v i₀ ∈ H := (QuotientAddGroup.eq_zero_iff (v i - v i₀)).mp
        (by change π (v i - v i₀) = 0; rw [map_sub, (Finset.mem_filter.mp hi).2, hi₀q, sub_self])
      have hj_mem : v j - v i₀ ∈ H := (QuotientAddGroup.eq_zero_iff (v j - v i₀)).mp
        (by change π (v j - v i₀) = 0; rw [map_sub, (Finset.mem_filter.mp hj).2, hi₀q, sub_self])
      have hwi : w i = ⟨v i - v i₀, hi_mem⟩ := dite_eq_left_of_eq_true (eq_true hi_mem)
      have hwj : w j = ⟨v j - v i₀, hj_mem⟩ := dite_eq_left_of_eq_true (eq_true hj_mem)
      rw [hwi, hwj, _root_.AddSubgroup.coe_sub]; dsimp only; abel
    let c' : Fin n → ℂ := fun i ↦ if i ∈ I q then c i else 0
    have hsum_eq :
        (∑ i ∈ I q, ∑ j ∈ I q,
          c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j)) =
        ∑ i : Fin n, ∑ j : Fin n, c' i * conj (c' j) * f (w i - w j) := by
      have h1 :
          (∑ i ∈ I q, ∑ j ∈ I q,
            c i * conj (c j) * PaperLib.AddSubgroup.extendZero H f (v i - v j)) =
          ∑ i ∈ I q, ∑ j ∈ I q, c' i * conj (c' j) * f (w i - w j) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
          rw [← hw_sub hi hj, PaperLib.AddSubgroup.extendZero_apply_coe]; simp [c', hi, hj]
      rw [h1]
      simp_rw [fun i : Fin n ↦ (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [c', hj] : (∑ j ∈ I q, c' i * conj (c' j) * f (w i - w j)) =
          ∑ j : Fin n, c' i * conj (c' j) * f (w i - w j))]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [c', hi]
    rw [hsum_eq]; exact TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hf n c' w

/-- Extending a positive-definite function `f : H → ℂ` on an additive subgroup `H ≤ G` by zero
outside `H` yields a positive-definite function on `G`. -/
theorem extendZero {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {f : H → ℂ}
    (hf : TauCeti.IsPositiveDefiniteSub f) :
    TauCeti.IsPositiveDefiniteSub (PaperLib.AddSubgroup.extendZero H f) :=
  (extendZero_iff H f).mpr hf

end PaperLib.IsPositiveDefiniteSub

/-! ### 3. Normalized indicator autocorrelations -/

namespace PaperLib.MeasureTheory

private lemma vadd_set_eq_preimage_sub {G : Type*} [AddCommGroup G] (g : G) (U : Set G) :
    g +ᵥ U = (fun y ↦ y - g) ⁻¹' U := by
  ext y; exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hy ↦ ⟨y - g, hy, by simp⟩⟩

private lemma indicator_mul_neg_indicator_eq {G R : Type*} [AddCommGroup G] [MulZeroOneClass R]
    (U : Set G) (g y : G) :
    U.indicator (1 : G → R) y * (-U).indicator (1 : G → R) (g - y) =
      (U ∩ (g +ᵥ U)).indicator (1 : G → R) y := by
  by_cases hyU : y ∈ U <;> by_cases hyg : y - g ∈ U
  · have hneg : g - y ∈ -U := by simpa [Set.mem_neg] using hyg
    have hvadd : y ∈ g +ᵥ U := ⟨y - g, hyg, by simp⟩
    rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hneg,
      Set.indicator_of_mem (Set.mem_inter hyU hvadd)]; simp
  · have hneg : g - y ∉ -U := by simpa [Set.mem_neg] using hyg
    have hvadd : y ∉ g +ᵥ U := by rintro ⟨u, hu, rfl⟩; exact hyg (by simpa using hu)
    rw [Set.indicator_of_mem hyU, Set.indicator_of_notMem hneg,
      Set.indicator_of_notMem fun h : y ∈ U ∩ (g +ᵥ U) ↦ hvadd h.2]; simp
  · simp [hyU]
  · simp [hyU]

section NormIndicatorSelfConv

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- Normalized indicator autocorrelation
`g ↦ ((μ U).toReal)⁻¹ * addGroupConv μ (U.indicator 1) ((-U).indicator 1) g`
of a subset `U ⊆ G` with respect to a measure `μ`. -/
noncomputable def normIndicatorSelfConv (μ : Measure G) (U : Set G) (g : G) : ℝ :=
  ((μ U).toReal)⁻¹ * addGroupConv μ (U.indicator 1) ((-U).indicator 1) g

/-- Function-level unfolding of `PaperLib.MeasureTheory.normIndicatorSelfConv`. -/
theorem normIndicatorSelfConv_def (μ : Measure G) (U : Set G) :
    normIndicatorSelfConv μ U =
      fun g ↦ ((μ U).toReal)⁻¹ * addGroupConv μ (U.indicator 1) ((-U).indicator 1) g := by
  ext g; rw [normIndicatorSelfConv]

/-- Pointwise evaluation of `PaperLib.MeasureTheory.normIndicatorSelfConv`. -/
@[grind =]
theorem normIndicatorSelfConv_apply (μ : Measure G) (U : Set G) (g : G) :
    normIndicatorSelfConv μ U g =
      ((μ U).toReal)⁻¹ * addGroupConv μ (U.indicator 1) ((-U).indicator 1) g := by
  rw [normIndicatorSelfConv]

/-- On a measurable-subtraction group, `normIndicatorSelfConv μ U g` equals the ratio
`(μ (U ∩ (g +ᵥ U))).toReal / (μ U).toReal` for every measurable `U`. -/
theorem normIndicatorSelfConv_eq_toReal_div [MeasurableSub G] (μ : Measure G) {U : Set G}
    (hU : MeasurableSet U) (g : G) :
    normIndicatorSelfConv μ U g = (μ (U ∩ (g +ᵥ U))).toReal / (μ U).toReal := by
  have hmeas : MeasurableSet (U ∩ (g +ᵥ U)) := by
    rw [vadd_set_eq_preimage_sub]; exact hU.inter (hU.preimage (measurable_sub_const g))
  rw [normIndicatorSelfConv_apply, addGroupConv_apply]
  simp_rw [indicator_mul_neg_indicator_eq]
  change ((μ U).toReal)⁻¹ * ∫ y, (U ∩ (g +ᵥ U)).indicator (fun _ ↦ (1 : ℝ)) y ∂μ = _
  rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one, Measure.real_def,
    div_eq_inv_mul]

/-- At the identity `0`, `normIndicatorSelfConv μ U 0 = 1` whenever `U` is measurable with
`0 < μ U < ∞`. -/
theorem normIndicatorSelfConv_zero [MeasurableSub G] (μ : Measure G) {U : Set G}
    (hU : MeasurableSet U) (hU_pos : 0 < μ U) (hU_top : μ U < ∞) :
    normIndicatorSelfConv μ U 0 = 1 := by
  rw [normIndicatorSelfConv_eq_toReal_div μ hU 0, zero_vadd, Set.inter_self]
  exact div_self (ENNReal.toReal_pos hU_pos.ne' hU_top.ne).ne'

/-- `normIndicatorSelfConv μ U` is everywhere nonnegative. -/
theorem normIndicatorSelfConv_nonneg (μ : Measure G) (U : Set G) (g : G) :
    0 ≤ normIndicatorSelfConv μ U g := by
  rw [normIndicatorSelfConv_apply, addGroupConv_apply]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ ?_)
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (g - y))

/-- On a measurable-subtraction group, `normIndicatorSelfConv μ U g ≤ 1` for every measurable `U`
of finite measure. -/
theorem normIndicatorSelfConv_le_one [MeasurableSub G] (μ : Measure G) {U : Set G}
    (hU : MeasurableSet U) (hU_top : μ U < ∞) (g : G) :
    normIndicatorSelfConv μ U g ≤ 1 := by
  rw [normIndicatorSelfConv_eq_toReal_div μ hU g]
  exact div_le_one_of_le₀
    (ENNReal.toReal_mono hU_top.ne (measure_mono Set.inter_subset_left)) ENNReal.toReal_nonneg

/-- The topological support of `normIndicatorSelfConv μ U` is contained in `closure (U - U)`. -/
theorem tsupport_normIndicatorSelfConv_subset [TopologicalSpace G] (μ : Measure G) (U : Set G) :
    tsupport (normIndicatorSelfConv μ U) ⊆ closure (U - U) := by
  refine closure_mono fun g hg ↦ ?_
  rw [Function.mem_support, normIndicatorSelfConv_apply, addGroupConv_apply] at hg
  have hex : ∃ y, U.indicator (1 : G → ℝ) y * (-U).indicator (1 : G → ℝ) (g - y) ≠ 0 := by
    by_contra h; push Not at h; exact right_ne_zero_of_mul hg (by simp [h])
  obtain ⟨y, hy⟩ := hex
  have hyU : y ∈ U := by by_contra h; simp [h] at hy
  have hyg : y - g ∈ U := by
    by_contra h; simp [(by simpa [Set.mem_neg] using h : g - y ∉ -U)] at hy
  exact ⟨y, hyU, y - g, hyg, sub_sub_cancel y g⟩

end NormIndicatorSelfConv

section NormIndicatorSelfConvLCA

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]

omit [T2Space G] in
private lemma measure_neg_eq (U : Set G) : μ (-U) = μ U :=
  (Measure.measurePreserving_neg μ).measure_preimage_emb
    (MeasurableEquiv.neg G).measurableEmbedding U

omit [T2Space G] in
/-- On an LCA group with regular Haar measure `μ`, `normIndicatorSelfConv μ U` is continuous for
every measurable set `U` of finite measure. -/
theorem continuous_normIndicatorSelfConv {U : Set G} (hU : MeasurableSet U) (hU_top : μ U < ∞) :
    Continuous (normIndicatorSelfConv μ U) := by
  have h1 : MemLp (U.indicator (1 : G → ℝ)) 2 μ :=
    memLp_indicator_const 2 hU.nullMeasurableSet (1 : ℝ) (Or.inr hU_top.ne)
  have h2 : MemLp ((-U).indicator (1 : G → ℝ)) 2 μ :=
    memLp_indicator_const 2 (measurable_neg hU).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_neg_eq μ U ▸ hU_top).ne)
  rw [normIndicatorSelfConv_def]
  exact continuous_const.mul (continuous_addGroupConv_of_memLp_two h1 h2)

omit [T2Space G] in
private lemma measurable_measure_inter_vadd {U : Set G} (hU : MeasurableSet U) (hU_top : μ U < ∞) :
    Measurable fun g : G ↦ μ (U ∩ (g +ᵥ U)) := by
  have heq : (fun g : G ↦ μ (U ∩ (g +ᵥ U))) =
      fun g : G ↦ ENNReal.ofReal ((μ U).toReal * normIndicatorSelfConv μ U g) := by
    ext g
    rw [normIndicatorSelfConv_eq_toReal_div μ hU g]
    by_cases hU0 : (μ U).toReal = 0
    · have hU_zero : μ U = 0 := by
        rcases eq_or_ne (μ U) 0 with h0 | hne
        · exact h0
        · exact False.elim ((ENNReal.toReal_pos hne hU_top.ne).ne' hU0)
      simp [hU0, le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hU_zero) bot_le]
    · rw [mul_div_cancel₀ _ hU0,
        ENNReal.ofReal_toReal ((measure_mono Set.inter_subset_left).trans_lt hU_top).ne]
  rw [heq]
  exact (continuous_const.mul
    (continuous_normIndicatorSelfConv μ hU hU_top)).measurable.ennreal_ofReal

private lemma exists_monotone_isCompact_exhaustion {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [μ.Regular] {U : Set α}
    (hU : MeasurableSet U) (hU_top : μ U < ∞) :
    ∃ K : ℕ → Set α, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      μ (U \ ⋃ n, K n) = 0 := by
  have hex (n : ℕ) : ∃ K : Set α, K ⊆ U ∧ IsCompact K ∧
      μ (U \ K) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    hU.exists_isCompact_sdiff_lt hU_top.ne
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
  choose K₀ hK₀U hK₀_cpt hK₀_diff using hex
  let K : ℕ → Set α := fun n ↦ ⋃ i ∈ Finset.range (n + 1), K₀ i
  refine ⟨K, fun m n hmn ↦ Set.biUnion_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
      fun _ _ ↦ Subset.rfl,
    fun n ↦ Finset.isCompact_biUnion _ fun i _ ↦ hK₀_cpt i,
    fun n ↦ Set.iUnion₂_subset fun i _ ↦ hK₀U i, ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε : ℝ))
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have h1 : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h2 : 1 < (ε : ℝ) * n := (div_lt_iff₀' hε_pos).mp hn; nlinarith
  exact ((measure_mono (Set.sdiff_subset_sdiff_right
    ((Set.subset_biUnion_of_mem (Finset.self_mem_range_succ n)).trans
      (Set.subset_iUnion K n)))).trans (hK₀_diff n).le).trans h1

private lemma integral_addGroupConv_indicator_compact {K : Set G} (hK : IsCompact K)
    {ψ : G → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ g, addGroupConv μ (K.indicator 1) ψ g ∂μ) = (μ K).toReal * ∫ z, ψ z ∂μ := by
  classical
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hKψ_cpt : IsCompact (K + tsupport ψ) := hK.add hψ_supp.isCompact
  have hconv_cont : Continuous (addGroupConv μ (K.indicator 1) ψ) :=
    continuous_addGroupConv_of_memLp_two
      (memLp_indicator_const 2 hK_meas.nullMeasurableSet (1 : ℝ) (Or.inr hK.measure_lt_top.ne))
      (hψ_cont.memLp_of_hasCompactSupport hψ_supp)
  have hconv_supp : HasCompactSupport (addGroupConv μ (K.indicator 1) ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hKψ_cpt fun g hg ↦ ?_
    by_contra hg_not
    refine Function.mem_support.mp hg ?_
    rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyK : y ∈ K
    · have hgy : g - y ∉ tsupport ψ := fun hgy ↦ hg_not ⟨y, hyK, g - y, hgy, add_sub_cancel y g⟩
      dsimp only; rw [image_eq_zero_of_notMem_tsupport (f := ψ) hgy, mul_zero]; rfl
    · simp [hyK]
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_; rw [Real.dist_eq]
  let A : ℝ := ((μ K).toReal + 1) * ((μ (K + tsupport ψ)).toReal + 1)
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := ε / A; have hδ_pos : 0 < δ := by positivity
  have hloc (z : G) : ∃ U W : Set G, IsOpen U ∧ z ∈ U ∧ IsOpen W ∧ (0 : G) ∈ W ∧
      ∀ u ∈ U, ∀ w ∈ W, |ψ (u - w) - ψ u| < δ := by
    have hopen : IsOpen {p : G × G | |ψ (p.1 - p.2) - ψ p.1| < δ} :=
      isOpen_lt (continuous_abs.comp ((hψ_cont.comp (continuous_fst.sub continuous_snd)).sub
        (hψ_cont.comp continuous_fst))) continuous_const
    obtain ⟨U, V, hU, hV, hzU, h0V, hsub⟩ := isOpen_prod_iff.mp hopen z 0 (by simpa using hδ_pos)
    exact ⟨U, V, hU, hzU, hV, h0V, fun u hu w hw ↦ hsub (Set.mk_mem_prod hu hw)⟩
  choose U W hU_open hzU hW_open h0W hUW using hloc
  obtain ⟨t_ψ, ht_ψ⟩ := hψ_supp.isCompact.elim_finite_subcover U hU_open
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzU z⟩
  let W₀ : Set G := ⋂ z ∈ t_ψ, W z
  have hW₀_open : IsOpen W₀ := isOpen_biInter_finset fun z _ ↦ hW_open z
  have h0W₀ : (0 : G) ∈ W₀ := Set.mem_iInter₂.mpr fun z _ ↦ h0W z
  let W₁ : Set G := W₀ ∩ (-W₀)
  have hW₁_open : IsOpen W₁ := hW₀_open.inter hW₀_open.neg
  have h0W₁ : (0 : G) ∈ W₁ := ⟨h0W₀, by simpa using h0W₀⟩
  have hψ_unif : ∀ u w : G, w ∈ W₁ → |ψ (u - w) - ψ u| < δ := by
    intro u w hw
    by_cases hu : u ∈ tsupport ψ
    · obtain ⟨z, hzt, huz⟩ := Set.mem_iUnion₂.mp (ht_ψ hu)
      exact hUW z u huz w (Set.mem_iInter₂.mp hw.1 z hzt)
    · by_cases huw : u - w ∈ tsupport ψ
      · obtain ⟨z, hzt, huwz⟩ := Set.mem_iUnion₂.mp (ht_ψ huw)
        have hnegw : -w ∈ W₀ := by simpa using hw.2
        have hstep := hUW z (u - w) huwz (-w) (Set.mem_iInter₂.mp hnegw z hzt)
        simpa [sub_neg_eq_add, sub_add_cancel, abs_sub_comm] using hstep
      · simp [image_eq_zero_of_notMem_tsupport hu, image_eq_zero_of_notMem_tsupport huw, hδ_pos]
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ hW₁_open.preimage (continuous_id.sub continuous_const))
    (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, show y - y ∈ W₁ by simpa using h0W₁⟩)
  let _ : Fintype t := ht_fin.fintype; let N : ℕ := Fintype.card t
  let e : Fin N ≃ t := (Fintype.equivFin t).symm; let x : Fin N → G := fun i ↦ (e i).val
  let Bset : Fin N → Set G := fun i ↦ {y | y - x i ∈ W₁}
  have hB_meas : ∀ i, MeasurableSet (Bset i) := fun i ↦
    (hW₁_open.preimage (continuous_id.sub continuous_const)).measurableSet
  let E : Fin N → Set G := fun i ↦ (K ∩ Bset i) \ ⋃ j < i, Bset j
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (hK_meas.inter (hB_meas i)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB_meas j)
  have hE_sub : ∀ i, E i ⊆ K := fun _ ↦ Set.sdiff_subset.trans inter_subset_left
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hyi hyj ↦ hyj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hyi.1.2⟩)
    · exact Set.disjoint_left.mpr fun _ hyi hyj ↦ hyi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hyj.1.2⟩)
  have hE_union : (⋃ i, E i) = K := by
    apply Set.Subset.antisymm (Set.iUnion_subset hE_sub)
    intro y hyK
    let s : Finset (Fin N) := Finset.univ.filter fun i ↦ y ∈ Bset i
    have hs : s.Nonempty := by
      obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hyK)
      exact ⟨e.symm ⟨z, hzt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Bset, x] using hyz⟩⟩
    let i₀ : Fin N := s.min' hs
    refine Set.mem_iUnion.mpr ⟨i₀, ⟨hyK, (Finset.mem_filter.mp (s.min'_mem hs)).2⟩, ?_⟩
    rw [Set.mem_iUnion₂]; push Not
    exact fun j hj hyj ↦
      not_lt_of_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩)) hj
  have hE_fin : ∀ i, μ (E i) ≠ ⊤ := fun i ↦
    ((measure_mono (hE_sub i)).trans_lt hK.measure_lt_top).ne
  have hsum_meas : (∑ i : Fin N, μ.real (E i)) = (μ K).toReal := by
    rw [← hE_union, ← Measure.real_def, measureReal_iUnion_fintype (μ := μ) hE_disj hE_meas hE_fin]
  have hsplit_g (g : G) : addGroupConv μ (K.indicator 1) ψ g =
      ∑ i : Fin N, ∫ y in E i, ψ (g - y) ∂μ := by
    rw [addGroupConv_apply]
    have hsum_fn : (fun y ↦ K.indicator (1 : G → ℝ) y * ψ (g - y)) =
        fun y ↦ ∑ i : Fin N, (E i).indicator (fun z ↦ ψ (g - z)) y := by
      ext y; by_cases hyK : y ∈ K
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hE_union.symm ▸ hyK)
        rw [Set.indicator_of_mem hyK, Pi.one_apply, one_mul, Finset.sum_eq_single i₀]
        · exact (Set.indicator_of_mem hi₀ (fun z ↦ ψ (g - z))).symm
        · intro i _ hi
          exact Set.indicator_of_notMem
            (fun hvi ↦ Set.disjoint_left.mp (hE_disj hi) hvi hi₀) (fun z ↦ ψ (g - z))
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      · rw [Set.indicator_of_notMem hyK, zero_mul]
        exact (Finset.sum_eq_zero fun i _ ↦
          Set.indicator_of_notMem (fun hvi ↦ hyK (hE_sub i hvi)) (fun z ↦ ψ (g - z))).symm
    have hint_e (i : Fin N) : Integrable ((E i).indicator fun z ↦ ψ (g - z)) μ :=
      ((hψ_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hψ_supp.comp_homeomorph (Homeomorph.subLeft g))).indicator (hE_meas i)
    rw [hsum_fn]
    have hint_sum (s : Finset (Fin N)) :
        Integrable (fun y ↦ ∑ i ∈ s, (E i).indicator (fun z ↦ ψ (g - z)) y) μ := by
      have h' : Integrable (∑ i ∈ s, (E i).indicator fun z ↦ ψ (g - z)) μ :=
        Finset.sum_induction _ (fun f ↦ Integrable f μ) (fun _ _ ha hb ↦ ha.add hb)
          (integrable_zero _ _ _) fun i _ ↦ hint_e i
      convert h' using 1; ext _; simp
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_e a) (hint_sum s), integral_indicator (hE_meas a), ih]
  let S_fn : G → ℝ := fun g ↦ ∑ i : Fin N, μ.real (E i) * ψ (g - x i)
  have hterm (i : Fin N) : Integrable (fun g ↦ μ.real (E i) * ψ (g - x i)) μ :=
    ((hψ_cont.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (hψ_supp.comp_homeomorph (Homeomorph.subRight (x i)))).const_mul _
  have hS_int : Integrable S_fn μ := by
    have h' : Integrable (∑ i : Fin N, fun g ↦ μ.real (E i) * ψ (g - x i)) μ :=
      Finset.sum_induction _ (fun f ↦ Integrable f μ) (fun _ _ ha hb ↦ ha.add hb)
        (integrable_zero _ _ _) fun i _ ↦ hterm i
    convert h' using 1; ext _; simp [S_fn]
  have hS_val : (∫ g, S_fn g ∂μ) = (μ K).toReal * ∫ z, ψ z ∂μ := by
    have hterm_val (i : Fin N) :
        (∫ g, μ.real (E i) * ψ (g - x i) ∂μ) = μ.real (E i) * ∫ z, ψ z ∂μ := by
      rw [integral_const_mul, integral_sub_right_eq_self]
    have hsum_int (s : Finset (Fin N)) :
        Integrable (fun g ↦ ∑ i ∈ s, μ.real (E i) * ψ (g - x i)) μ := by
      have h' : Integrable (∑ i ∈ s, fun g ↦ μ.real (E i) * ψ (g - x i)) μ :=
        Finset.sum_induction _ (fun f ↦ Integrable f μ) (fun _ _ ha hb ↦ ha.add hb)
          (integrable_zero _ _ _) fun i _ ↦ hterm i
      convert h' using 1; ext _; simp
    have hsum_eq : (∫ g, ∑ i : Fin N, μ.real (E i) * ψ (g - x i) ∂μ) =
        ∑ i : Fin N, ∫ g, μ.real (E i) * ψ (g - x i) ∂μ := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hterm a) (hsum_int s), ih]
    dsimp only [S_fn]; rw [hsum_eq]; simp_rw [hterm_val, ← Finset.sum_mul, hsum_meas]
  rw [← hS_val, ← integral_sub (hconv_cont.integrable_of_hasCompactSupport hconv_supp) hS_int]
  have hpt (g : G) : |addGroupConv μ (K.indicator 1) ψ g - S_fn g| ≤
      (K + tsupport ψ).indicator (fun _ ↦ δ * (μ K).toReal) g := by
    by_cases hg : g ∈ K + tsupport ψ
    · rw [Set.indicator_of_mem hg, hsplit_g g]; dsimp only [S_fn]; rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin N, ((∫ y in E i, ψ (g - y) ∂μ) - μ.real (E i) * ψ (g - x i))|
          ≤ ∑ i : Fin N, |(∫ y in E i, ψ (g - y) ∂μ) - μ.real (E i) * ψ (g - x i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, δ * μ.real (E i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have : IsFiniteMeasure (μ.restrict (E i)) := ⟨by simpa using (hE_fin i).lt_top⟩
            have hc : μ.real (E i) * ψ (g - x i) = ∫ _ in E i, ψ (g - x i) ∂μ := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul]
            have hψg_int : Integrable (fun y ↦ ψ (g - y)) μ :=
              (hψ_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
                (hψ_supp.comp_homeomorph (Homeomorph.subLeft g))
            rw [hc, ← integral_sub hψg_int.integrableOn (integrableOn_const (hs := hE_fin i)),
              ← Real.norm_eq_abs]
            refine (norm_integral_le_of_norm_le_const (C := δ)
              ((ae_restrict_iff' (hE_meas i)).mpr (ae_of_all _ fun y hy ↦ ?_))).trans ?_
            · rw [Real.norm_eq_abs, show g - y = (g - x i) - (y - x i) by abel]
              exact (hψ_unif (g - x i) (y - x i) hy.1.2).le
            · rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
        _ = δ * (μ K).toReal := by rw [← Finset.mul_sum, hsum_meas]
    · rw [Set.indicator_of_notMem hg]
      have h1 : addGroupConv μ (K.indicator 1) ψ g = 0 := by
        rw [addGroupConv_apply]
        refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hyK : y ∈ K
        · have hgy : g - y ∉ tsupport ψ := fun hgy ↦ hg ⟨y, hyK, g - y, hgy, add_sub_cancel y g⟩
          dsimp only; rw [image_eq_zero_of_notMem_tsupport (f := ψ) hgy, mul_zero]; rfl
        · simp [hyK]
      have h2 : S_fn g = 0 := by
        dsimp only [S_fn]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hgx : g - x i ∉ tsupport ψ := fun hgx ↦
          hg ⟨x i, ht_sub (e i).property, g - x i, hgx, add_sub_cancel (x i) g⟩
        rw [image_eq_zero_of_notMem_tsupport (f := ψ) hgx]; simp
      rw [h1, h2]; simp
  have hint_dom : Integrable ((K + tsupport ψ).indicator fun _ ↦ δ * (μ K).toReal) μ :=
    (integrableOn_const (hs := hKψ_cpt.measure_lt_top.ne)).integrable_indicator
      hKψ_cpt.isClosed.measurableSet
  calc |∫ g, (addGroupConv μ (K.indicator 1) ψ g - S_fn g) ∂μ|
      = ‖∫ g, (addGroupConv μ (K.indicator 1) ψ g - S_fn g) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ g, (K + tsupport ψ).indicator (fun _ ↦ δ * (μ K).toReal) g ∂μ :=
        norm_integral_le_of_norm_le hint_dom (ae_of_all _ hpt)
    _ = (μ (K + tsupport ψ)).toReal * (δ * (μ K).toReal) := by
        rw [integral_indicator_const _ hKψ_cpt.isClosed.measurableSet,
          Measure.real_def, smul_eq_mul]
    _ = δ * ((μ K).toReal * (μ (K + tsupport ψ)).toReal) := by ring
    _ < δ * A := mul_lt_mul_of_pos_left
        (by dsimp only [A]; nlinarith [ENNReal.toReal_nonneg (a := μ K),
          ENNReal.toReal_nonneg (a := μ (K + tsupport ψ))]) hδ_pos
    _ = ε := by dsimp [δ]; field_simp [hA_pos.ne']

private lemma lintegral_measure_inter_vadd_eq {U : Set G} (hU : MeasurableSet U)
    (hU_top : μ U < ∞) : ∫⁻ g, μ (U ∩ (g +ᵥ U)) ∂μ = μ U * μ U := by
  have hstep (K : Set G) (hK_cpt : IsCompact K) : ∫⁻ g, μ (K ∩ (g +ᵥ K)) ∂μ = μ K * μ K := by
    have hK_meas : MeasurableSet K := hK_cpt.measurableSet
    have hKK_cpt : IsCompact (K - K) := by rw [sub_eq_add_neg]; exact hK_cpt.add hK_cpt.neg
    have hreal_eq : (∫ g, addGroupConv μ (K.indicator 1) ((-K).indicator 1) g ∂μ) =
        (μ K).toReal * (μ K).toReal := by
      obtain ⟨K', hK'_cpt, hUK'⟩ := exists_compact_superset hK_cpt.neg
      have hKK'_cpt : IsCompact (K + K') := hK_cpt.add hK'_cpt
      have hex_W (n : ℕ) : ∃ W : Set G, -K ⊆ W ∧ IsOpen W ∧
          μ W < μ (-K) + ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
        (-K).exists_isOpen_lt_add hK_cpt.neg.measure_lt_top.ne
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
      choose W₀ hUW₀ hW₀_open hW₀_lt using hex_W
      let W : ℕ → Set G := fun n ↦ W₀ n ∩ interior K'
      have hUW (n : ℕ) : -K ⊆ W n := Set.subset_inter (hUW₀ n) hUK'
      have hW_open (n : ℕ) : IsOpen (W n) := (hW₀_open n).inter isOpen_interior
      have hWK' (n : ℕ) : W n ⊆ K' := Set.inter_subset_right.trans interior_subset
      have hW_diff (n : ℕ) : μ (W n \ (-K)) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
        measure_sdiff_lt_of_lt_add (measurable_neg hK_meas).nullMeasurableSet (hUW n)
          hK_cpt.neg.measure_lt_top.ne ((measure_mono Set.inter_subset_left).trans_lt (hW₀_lt n))
      have hex_ψ (n : ℕ) : ∃ ψ : G → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
          (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ -K, ψ x = 1) ∧ (∀ x ∉ W n, ψ x = 0) := by
        let ι : G → OnePoint G := (↑)
        have hι_open : Topology.IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
        have hAB_disj : Disjoint ((ι '' W n)ᶜ) (ι '' (-K)) := by
          rw [Set.disjoint_left]; rintro _ hA ⟨x, hxU, rfl⟩
          exact hA (Set.mem_image_of_mem ι (hUW n hxU))
        obtain ⟨ψ₀, hψ₀_A, hψ₀_B, hψ₀_Icc⟩ := exists_continuous_zero_one_of_isClosed
          (isClosed_compl_iff.mpr (hι_open.isOpenMap (W n) (hW_open n)))
          (hK_cpt.neg.image hι_open.continuous).isClosed hAB_disj
        refine ⟨fun x ↦ ψ₀ (ι x), ψ₀.continuous.comp hι_open.continuous, ?_,
          fun x ↦ hψ₀_Icc (ι x), fun x hxU ↦ hψ₀_B (Set.mem_image_of_mem ι hxU),
          fun x hxW ↦ hψ₀_A fun ⟨y, hyW, hy_eq⟩ ↦ hxW (hι_open.injective hy_eq ▸ hyW)⟩
        exact hK'_cpt.of_isClosed_subset isClosed_closure
          (closure_minimal (fun x hx ↦ by
            by_contra hxK'; refine hx (hψ₀_A fun ⟨y, hyW, hy_eq⟩ ↦ ?_)
            exact hxK' (hWK' n (hι_open.injective hy_eq ▸ hyW))) hK'_cpt.isClosed)
      choose ψ hψ_cont hψ_supp hψ_Icc hψ_one hψ_zero using hex_ψ
      have hconv0_cont : Continuous (addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ))) :=
        continuous_addGroupConv_of_memLp_two
          (memLp_indicator_const 2 hK_meas.nullMeasurableSet (1 : ℝ)
            (Or.inr hK_cpt.measure_lt_top.ne))
          (memLp_indicator_const 2 (measurable_neg hK_meas).nullMeasurableSet (1 : ℝ)
            (Or.inr hK_cpt.neg.measure_lt_top.ne))
      have hconv0_supp :
          HasCompactSupport (addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ))) := by
        refine HasCompactSupport.of_support_subset_isCompact hKK_cpt fun g hg ↦ ?_
        by_contra hg_not; refine Function.mem_support.mp hg ?_
        rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hyK : y ∈ K
        · have hgy : g - y ∉ -K := fun hgy ↦
            hg_not ⟨y, hyK, -(g - y), by simpa using hgy, by abel_nf⟩
          simp [hgy]
        · simp [hyK]
      have hlim_lhs : Tendsto (fun n ↦ ∫ g, addGroupConv μ (K.indicator 1) (ψ n) g ∂μ) atTop
          (𝓝 (∫ g, addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ)) g ∂μ)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        let M : ℝ := ((μ K).toReal + 1) * ((μ (K + K')).toReal + 1)
        have hM_pos : 0 < M := by positivity
        obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hconv_n_int : Integrable (fun g ↦ addGroupConv μ (K.indicator 1) (ψ n) g) μ :=
          (continuous_addGroupConv_of_memLp_two
            (memLp_indicator_const 2 hK_meas.nullMeasurableSet (1 : ℝ)
              (Or.inr hK_cpt.measure_lt_top.ne))
            ((hψ_cont n).memLp_of_hasCompactSupport
              (hψ_supp n))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hKK'_cpt fun g hg ↦ by
                by_contra hg_not; refine Function.mem_support.mp hg ?_
                rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
                by_cases hyK : y ∈ K
                · have hgy : g - y ∉ W n := fun hgy ↦
                    hg_not ⟨y, hyK, g - y, hWK' n hgy, add_sub_cancel y g⟩
                  simp [hψ_zero n (g - y) hgy]
                · simp [hyK])
        rw [Real.dist_eq, ← integral_sub hconv_n_int
          (hconv0_cont.integrable_of_hasCompactSupport hconv0_supp)]
        have hpt_g (g : G) : |addGroupConv μ (K.indicator 1) (ψ n) g -
            addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ)) g| ≤
            (K + K').indicator (fun _ ↦ (μ (W n \ (-K))).toReal) g := by
          by_cases hg : g ∈ K + K'
          · rw [Set.indicator_of_mem hg, addGroupConv_apply, addGroupConv_apply]
            have hK2 : MemLp (K.indicator (1 : G → ℝ)) 2 μ :=
              memLp_indicator_const 2 hK_meas.nullMeasurableSet (1 : ℝ)
                (Or.inr hK_cpt.measure_lt_top.ne)
            have hψ2 : MemLp (fun y ↦ ψ n (g - y)) 2 μ :=
              ((hψ_cont n).memLp_of_hasCompactSupport (hψ_supp n)).comp_measurePreserving
                (Measure.measurePreserving_sub_left μ g)
            have hneg2 : MemLp (fun y ↦ (-K).indicator (1 : G → ℝ) (g - y)) 2 μ :=
              (memLp_indicator_const 2 (measurable_neg hK_meas).nullMeasurableSet (1 : ℝ)
                (Or.inr hK_cpt.neg.measure_lt_top.ne)).comp_measurePreserving
                (Measure.measurePreserving_sub_left μ g)
            have hint_sub :
                (∫ y, K.indicator (1 : G → ℝ) y * ψ n (g - y) ∂μ) -
                  (∫ y, K.indicator (1 : G → ℝ) y * (-K).indicator (1 : G → ℝ) (g - y) ∂μ) =
                ∫ y, (K.indicator (1 : G → ℝ) y * ψ n (g - y) -
                  K.indicator (1 : G → ℝ) y * (-K).indicator (1 : G → ℝ) (g - y)) ∂μ :=
              (integral_sub (hK2.integrable_mul hψ2) (hK2.integrable_mul hneg2)).symm
            rw [hint_sub]
            have hpt_y (y : G) : ‖K.indicator (1 : G → ℝ) y * ψ n (g - y) -
                K.indicator (1 : G → ℝ) y * (-K).indicator (1 : G → ℝ) (g - y)‖ ≤
                (W n \ (-K)).indicator (1 : G → ℝ) (g - y) := by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
              have h1 : |K.indicator (1 : G → ℝ) y| ≤ 1 := by by_cases hy : y ∈ K <;> simp [hy]
              have h2 : |ψ n (g - y) - (-K).indicator (1 : G → ℝ) (g - y)| ≤
                  (W n \ (-K)).indicator (1 : G → ℝ) (g - y) := by
                by_cases hgyK : g - y ∈ -K
                · simp [hgyK, hψ_one n (g - y) hgyK]
                · by_cases hgyW : g - y ∈ W n
                  · have h01 := hψ_Icc n (g - y); simp [hgyK, hgyW, abs_of_nonneg h01.1, h01.2]
                  · simp [hgyK, hgyW, hψ_zero n (g - y) hgyW]
              exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            have hdom : Integrable (fun y ↦ (W n \ (-K)).indicator (1 : G → ℝ) (g - y)) μ := by
              have hb : Integrable ((W n \ (-K)).indicator (1 : G → ℝ)) μ :=
                (integrableOn_const
                  (hs := ((hW_diff n).trans ENNReal.ofReal_lt_top).ne)).integrable_indicator
                  ((hW_open n).measurableSet.diff (measurable_neg hK_meas))
              exact ((Measure.measurePreserving_sub_left μ g).integrable_comp
                hb.aestronglyMeasurable).mpr hb
            calc |∫ y, (K.indicator (1 : G → ℝ) y * ψ n (g - y) -
                    K.indicator (1 : G → ℝ) y * (-K).indicator (1 : G → ℝ) (g - y)) ∂μ|
                = ‖∫ y, (K.indicator (1 : G → ℝ) y * ψ n (g - y) -
                    K.indicator (1 : G → ℝ) y * (-K).indicator (1 : G → ℝ) (g - y)) ∂μ‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ∫ y, (W n \ (-K)).indicator (1 : G → ℝ) (g - y) ∂μ :=
                  norm_integral_le_of_norm_le hdom (ae_of_all _ hpt_y)
              _ = (μ (W n \ (-K))).toReal := by
                  rw [(Measure.measurePreserving_sub_left μ g).integral_comp
                    (Homeomorph.subLeft g).measurableEmbedding
                    ((W n \ (-K)).indicator (1 : G → ℝ))]
                  exact (integral_indicator_const (1 : ℝ)
                    ((hW_open n).measurableSet.diff (measurable_neg hK_meas))).trans
                    (by simp [Measure.real_def])
          · rw [Set.indicator_of_notMem hg]
            have ha : addGroupConv μ (K.indicator (1 : G → ℝ)) (ψ n) g = 0 := by
              rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
              by_cases hyK : y ∈ K
              · have hgy : g - y ∉ W n := fun hgy ↦
                  hg ⟨y, hyK, g - y, hWK' n hgy, add_sub_cancel y g⟩
                simp [hψ_zero n (g - y) hgy]
              · simp [hyK]
            have hb :
                addGroupConv μ (K.indicator (1 : G → ℝ)) ((-K).indicator (1 : G → ℝ)) g = 0 := by
              rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
              by_cases hyK : y ∈ K
              · have hgy : g - y ∉ -K := fun hgy ↦
                  hg ⟨y, hyK, g - y, interior_subset (hUK' hgy), add_sub_cancel y g⟩
                simp [hgy]
              · simp [hyK]
            rw [ha, hb, sub_self, abs_zero]
        have hdom_g : Integrable ((K + K').indicator fun _ ↦ (μ (W n \ (-K))).toReal) μ :=
          (integrableOn_const (hs := hKK'_cpt.measure_lt_top.ne)).integrable_indicator
            hKK'_cpt.isClosed.measurableSet
        have hdiff_le : (μ (W n \ (-K))).toReal ≤ 1 / (n + 1 : ℝ) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW_diff n).le
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
        calc |∫ g, (addGroupConv μ (K.indicator 1) (ψ n) g -
                addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ)) g) ∂μ|
            = ‖∫ g, (addGroupConv μ (K.indicator 1) (ψ n) g -
                addGroupConv μ (K.indicator 1) ((-K).indicator (1 : G → ℝ)) g) ∂μ‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ g, (K + K').indicator (fun _ ↦ (μ (W n \ (-K))).toReal) g ∂μ :=
              norm_integral_le_of_norm_le hdom_g (ae_of_all _ hpt_g)
          _ = (μ (K + K')).toReal * (μ (W n \ (-K))).toReal := by
              rw [integral_indicator_const _ hKK'_cpt.isClosed.measurableSet, Measure.real_def,
                smul_eq_mul]
          _ ≤ M * (1 / (n + 1 : ℝ)) := mul_le_mul
              (by dsimp only [M]; nlinarith [ENNReal.toReal_nonneg (a := μ K),
                ENNReal.toReal_nonneg (a := μ (K + K'))])
              hdiff_le ENNReal.toReal_nonneg (by positivity)
          _ < ε := by
              rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
              have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              have hN' : M < ε * N := (div_lt_iff₀' hε).mp hN
              nlinarith
      have hlim_rhs : Tendsto (fun n ↦ (μ K).toReal * ∫ z, ψ n z ∂μ) atTop
          (𝓝 ((μ K).toReal * (μ K).toReal)) := by
        have h_int_lim : Tendsto (fun n ↦ ∫ z, ψ n z ∂μ) atTop (𝓝 (μ K).toReal) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have heq_neg : (μ K).toReal = ∫ z, (-K).indicator (1 : G → ℝ) z ∂μ := by
            have h1 : (∫ z, (-K).indicator (1 : G → ℝ) z ∂μ) = (μ (-K)).toReal :=
              (integral_indicator_const (1 : ℝ) (measurable_neg hK_meas)).trans
                (by simp [Measure.real_def])
            rw [h1, measure_neg_eq]
          rw [Real.dist_eq, heq_neg]
          have hsub_z : (∫ z, ψ n z ∂μ) - (∫ z, (-K).indicator (1 : G → ℝ) z ∂μ) =
              ∫ z, (ψ n z - (-K).indicator (1 : G → ℝ) z) ∂μ :=
            (integral_sub
              ((hψ_cont n).integrable_of_hasCompactSupport (hψ_supp n))
              ((integrableOn_const (hs := hK_cpt.neg.measure_lt_top.ne)).integrable_indicator
                (measurable_neg hK_meas))).symm
          rw [hsub_z]
          have hpt_z (z : G) : ‖ψ n z - (-K).indicator (1 : G → ℝ) z‖ ≤
              (W n \ (-K)).indicator (1 : G → ℝ) z := by
            rw [Real.norm_eq_abs]; by_cases hzK : z ∈ -K
            · simp [hzK, hψ_one n z hzK]
            · by_cases hzW : z ∈ W n
              · have h01 := hψ_Icc n z; simp [hzK, hzW, abs_of_nonneg h01.1, h01.2]
              · simp [hzK, hzW, hψ_zero n z hzW]
          have hdom_z : Integrable ((W n \ (-K)).indicator (1 : G → ℝ)) μ :=
            (integrableOn_const
              (hs := ((hW_diff n).trans ENNReal.ofReal_lt_top).ne)).integrable_indicator
              ((hW_open n).measurableSet.diff (measurable_neg hK_meas))
          have hdiff_le : (μ (W n \ (-K))).toReal ≤ 1 / (n + 1 : ℝ) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW_diff n).le
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          calc |∫ z, (ψ n z - (-K).indicator (1 : G → ℝ) z) ∂μ|
              = ‖∫ z, (ψ n z - (-K).indicator (1 : G → ℝ) z) ∂μ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ z, (W n \ (-K)).indicator (1 : G → ℝ) z ∂μ :=
                norm_integral_le_of_norm_le hdom_z (ae_of_all _ hpt_z)
            _ = (μ (W n \ (-K))).toReal :=
                (integral_indicator_const (1 : ℝ)
                  ((hW_open n).measurableSet.diff (measurable_neg hK_meas))).trans
                  (by simp [Measure.real_def])
            _ ≤ 1 / (n + 1 : ℝ) := hdiff_le
            _ < ε := by
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
                have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
                have hN' : 1 < ε * N := (div_lt_iff₀' hε).mp hN
                nlinarith
        exact tendsto_const_nhds.mul h_int_lim
      have heq_n (n : ℕ) : (∫ g, addGroupConv μ (K.indicator 1) (ψ n) g ∂μ) =
          (μ K).toReal * ∫ z, ψ n z ∂μ :=
        integral_addGroupConv_indicator_compact μ hK_cpt (hψ_cont n) (hψ_supp n)
      simp only [heq_n] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    have hint0 :
        Integrable (addGroupConv μ (K.indicator (1 : G → ℝ)) ((-K).indicator (1 : G → ℝ))) μ := by
      have hcont := continuous_addGroupConv_of_memLp_two
        (memLp_indicator_const (μ := μ) 2 hK_meas.nullMeasurableSet (1 : ℝ)
          (Or.inr hK_cpt.measure_lt_top.ne))
        (memLp_indicator_const (μ := μ) 2 (measurable_neg hK_meas).nullMeasurableSet (1 : ℝ)
          (Or.inr hK_cpt.neg.measure_lt_top.ne))
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hKK_cpt fun g hg ↦ ?_)
      by_contra hg_not; refine Function.mem_support.mp hg ?_
      rw [addGroupConv_apply]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hyK : y ∈ K
      · have hgy : g - y ∉ -K := fun hgy ↦
          hg_not ⟨y, hyK, -(g - y), by simpa using hgy, by abel_nf⟩
        simp [hgy]
      · simp [hyK]
    have hpt_enn (g : G) : μ (K ∩ (g +ᵥ K)) =
        ENNReal.ofReal (addGroupConv μ (K.indicator 1) ((-K).indicator 1) g) := by
      have hm : MeasurableSet (K ∩ (g +ᵥ K)) := by
        rw [vadd_set_eq_preimage_sub]
        exact hK_meas.inter (hK_meas.preimage (measurable_sub_const g))
      rw [addGroupConv_apply]
      simp_rw [indicator_mul_neg_indicator_eq]
      change μ (K ∩ (g +ᵥ K)) =
        ENNReal.ofReal (∫ y, (K ∩ (g +ᵥ K)).indicator (fun _ ↦ (1 : ℝ)) y ∂μ)
      rw [integral_indicator_const (1 : ℝ) hm, Measure.real_def, smul_eq_mul, mul_one,
        ENNReal.ofReal_toReal
          ((measure_mono Set.inter_subset_left).trans_lt hK_cpt.measure_lt_top).ne]
    simp_rw [hpt_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ fun g ↦ by
          rw [addGroupConv_apply]; refine integral_nonneg fun y ↦ ?_
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (g - y))),
      hreal_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne]
  apply le_antisymm
  · obtain ⟨K, hK_mono, hK_cpt, hK_sub, hnull⟩ := exists_monotone_isCompact_exhaustion μ hU hU_top
    have hpt_sup (g : G) : μ (U ∩ (g +ᵥ U)) = ⨆ n, μ (K n ∩ (g +ᵥ K n)) := by
      have hmono_g : Monotone fun n ↦ K n ∩ (g +ᵥ K n) := fun m n hmn ↦
        Set.inter_subset_inter (hK_mono hmn) (Set.vadd_set_mono (hK_mono hmn))
      rw [← hmono_g.measure_iUnion]
      refine le_antisymm ?_ (measure_mono (Set.iUnion_subset fun n ↦
        Set.inter_subset_inter (hK_sub n) (Set.vadd_set_mono (hK_sub n))))
      have hsub_u : U ∩ (g +ᵥ U) ⊆ (⋃ n, K n ∩ (g +ᵥ K n)) ∪ ((U \ ⋃ n, K n) ∪
          (g +ᵥ (U \ ⋃ n, K n))) := by
        rintro y ⟨hyU, hy_vadd⟩
        by_cases hyK : y ∈ ⋃ n, K n
        · obtain ⟨u, huU, rfl⟩ := hy_vadd
          by_cases huK : u ∈ ⋃ n, K n
          · obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hyK
            obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp huK
            exact Or.inl (Set.mem_iUnion.mpr ⟨max n₁ n₂,
              hK_mono (le_max_left n₁ n₂) hn₁, u, hK_mono (le_max_right n₁ n₂) hn₂, rfl⟩)
          · exact Or.inr (Or.inr ⟨u, ⟨huU, huK⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨hyU, hyK⟩)
      have hnull_vadd : μ (g +ᵥ (U \ ⋃ n, K n)) = 0 := by
        rw [vadd_set_eq_preimage_sub, (measurePreserving_sub_right μ g).measure_preimage
          (hU.diff (MeasurableSet.iUnion fun n ↦ (hK_cpt n).measurableSet)).nullMeasurableSet]
        exact hnull
      exact (measure_mono hsub_u).trans ((measure_union_le _ _).trans
        ((add_le_add le_rfl (measure_union_le _ _)).trans_eq
          (by rw [hnull, hnull_vadd, add_zero, add_zero])))
    simp_rw [hpt_sup]
    have hmono_fn : Monotone fun (n : ℕ) (g : G) ↦ μ (K n ∩ (g +ᵥ K n)) := fun m n hmn g ↦
      measure_mono (Set.inter_subset_inter (hK_mono hmn) (Set.vadd_set_mono (hK_mono hmn)))
    rw [lintegral_iSup (fun n ↦ measurable_measure_inter_vadd μ (hK_cpt n).measurableSet
      (hK_cpt n).measure_lt_top) hmono_fn]
    exact iSup_le fun n ↦ (hstep (K n) (hK_cpt n)).trans_le
      (mul_le_mul' (measure_mono (hK_sub n)) (measure_mono (hK_sub n)))
  · conv_lhs => rw [hU.measure_eq_iSup_isCompact_of_ne_top hU_top.ne]
    simp_rw [ENNReal.iSup_mul]
    refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hK_cpt ↦ ?_
    simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun K' ↦ iSup_le fun hK'U ↦ iSup_le fun hK'_cpt ↦ ?_
    have hLU : K ∪ K' ⊆ U := Set.union_subset hKU hK'U
    exact (mul_le_mul' (measure_mono Set.subset_union_left)
      (measure_mono Set.subset_union_right)).trans
      ((hstep (K ∪ K') (hK_cpt.union hK'_cpt)).symm.trans_le
        (lintegral_mono fun g ↦ measure_mono
          (Set.inter_subset_inter hLU (Set.vadd_set_mono hLU))))

/-- On an LCA group with regular Haar measure `μ`, `normIndicatorSelfConv μ U` is `μ`-integrable
for every measurable set `U` of finite measure. -/
theorem integrable_normIndicatorSelfConv {U : Set G} (hU : MeasurableSet U) (hU_top : μ U < ∞) :
    Integrable (normIndicatorSelfConv μ U) μ := by
  refine ⟨(continuous_normIndicatorSelfConv μ hU hU_top).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have hpt (g : G) : ‖normIndicatorSelfConv μ U g‖ₑ =
      ENNReal.ofReal ((μ U).toReal)⁻¹ * μ (U ∩ (g +ᵥ U)) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (normIndicatorSelfConv_nonneg μ U g),
      normIndicatorSelfConv_eq_toReal_div μ hU g, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal ((measure_mono Set.inter_subset_left).trans_lt hU_top).ne]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (measurable_measure_inter_vadd μ hU hU_top),
    lintegral_measure_inter_vadd_eq μ hU hU_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hU_top hU_top)

/-- On an LCA group with regular Haar measure `μ`, the Bochner integral of
`normIndicatorSelfConv μ U` equals `(μ U).toReal` for every measurable set `U` of positive finite
measure. -/
theorem integral_normIndicatorSelfConv {U : Set G} (hU : MeasurableSet U) (hU_pos : 0 < μ U)
    (hU_top : μ U < ∞) : ∫ g, normIndicatorSelfConv μ U g ∂μ = (μ U).toReal := by
  have hint := integrable_normIndicatorSelfConv μ hU hU_top
  have hlint :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (normIndicatorSelfConv_nonneg μ U))).symm
  have hpt (g : G) : ENNReal.ofReal (normIndicatorSelfConv μ U g) =
      ENNReal.ofReal ((μ U).toReal)⁻¹ * μ (U ∩ (g +ᵥ U)) := by
    rw [normIndicatorSelfConv_eq_toReal_div μ hU g, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal ((measure_mono Set.inter_subset_left).trans_lt hU_top).ne]
  have henn : ENNReal.ofReal (∫ g, normIndicatorSelfConv μ U g ∂μ) =
      ENNReal.ofReal (μ U).toReal := by
    rw [← hlint]; simp_rw [hpt]
    rw [lintegral_const_mul _ (measurable_measure_inter_vadd μ hU hU_top),
      lintegral_measure_inter_vadd_eq μ hU hU_top,
      ← ENNReal.ofReal_toReal hU_top.ne, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hU_pos.ne' hU_top.ne).ne', one_mul]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (normIndicatorSelfConv_nonneg μ U))
    ENNReal.toReal_nonneg).mp henn

end NormIndicatorSelfConvLCA

/-- For any measurable set `U` of finite measure with respect to a left-invariant measure `μ` on an
additive commutative group `G`, the complexified normalized indicator autocorrelation
`g ↦ (normIndicatorSelfConv μ U g : ℂ)` is positive definite. -/
theorem isPositiveDefiniteSub_normIndicatorSelfConv
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] {U : Set G} (hU : MeasurableSet U) (hU_top : μ U < ∞) :
    TauCeti.IsPositiveDefiniteSub fun g ↦ (normIndicatorSelfConv μ U g : ℂ) := by
  let ψ : G → ℂ := U.indicator 1
  have hauto := isPositiveDefiniteSub_addGroupConv_conj_neg
    (memLp_indicator_const 2 hU.nullMeasurableSet (1 : ℂ) (Or.inr hU_top.ne))
  have heq : (fun g ↦ (normIndicatorSelfConv μ U g : ℂ)) =
      fun g ↦ (((μ U).toReal)⁻¹ : ℂ) * addGroupConv μ ψ (fun y ↦ conj (ψ (-y))) g := by
    ext g
    rw [normIndicatorSelfConv_apply, addGroupConv_apply, addGroupConv_apply,
      Complex.ofReal_mul, Complex.ofReal_inv, ← integral_complex_ofReal]
    congr 2 with y
    by_cases hyU : y ∈ U <;> by_cases hyg : y - g ∈ U
    · simp [ψ, hyU, hyg, (by simpa [Set.mem_neg] using hyg : g - y ∈ -U)]
    · simp [ψ, hyU, hyg, (by simpa [Set.mem_neg] using hyg : g - y ∉ -U)]
    · simp [ψ, hyU]
    · simp [ψ, hyU]
  rw [heq]
  exact hauto.const_mul (by exact_mod_cast (inv_nonneg.mpr ENNReal.toReal_nonneg))

end PaperLib.MeasureTheory
