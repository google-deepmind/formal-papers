/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.Equitable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.McDiarmid.Basic

/-!
# Cut-Distance Bounds for Matrix/Step Graphons and Coarse-Equitable Rounding

This module establishes sharp $\ell_1$ vertex-weight perturbation bounds in cut distance for
matrix graphons (`Graphon.ofMatrix`), their measurable pullbacks, and general `stepGraphon`s,
together with the Hamming-to-cut-distance comparison for finite-graph graphons and probabilistic
rounding of fine step graphons into finite simple graphs carrying an exact coarse equitable
partition.

## Main declarations

- `DenseGraphLimits.cutDist_ofMatrix_le_sum_abs_measureReal_sub`:
  for a symmetric `[0, 1]`-valued matrix `b` on a finite measurable singleton space `κ`, changing
  the vertex probability measure from `ν₁` to `ν₂` moves `Graphon.ofMatrix` in cut distance by at
  most `∑ s, |ν₁.real {s} - ν₂.real {s}|`.
- `DenseGraphLimits.cutDist_comap_ofMatrix_le`,
  `DenseGraphLimits.cutDist_comap_ofMatrix_stepGraphon_le`:
  pullback and `stepGraphon` specializations bounding the cut distance by the $\ell_1$ fiber-measure
  discrepancy.
- `DenseGraphLimits.cutDist_finiteGraphGraphon_le_hamming`:
  the cut distance between two `N`-vertex finite-graph graphons is bounded by their normalized
  ordered-pair Hamming distance.
- `DenseGraphLimits.exists_equitable_graph_cutDist_comap_ofMatrix_le`,
  `DenseGraphLimits.exists_equitable_graph_cutDist_stepGraphon_le`:
  uniformly in the fine partition size `r`, for every `m` and `δ > 0` there is a threshold `N₀`
  such that any fine weighted configuration on `Fin N` (`N ≥ N₀`) rounds to a finite simple graph
  `G` whose coarse partition is equitable with prescribed integer degree matrix `D` and whose cut
  distance to the fine matrix pullback (or `stepGraphon`) is bounded by `δ` plus five times the
  normalized coarse degree-rounding discrepancy.
- `DenseGraphLimits.cutDist_ofMatrix_const_half_eq_zero`,
  `DenseGraphLimits.cutDist_ofMatrix_corner_eq`,
  `DenseGraphLimits.exists_equitable_graph_cutDist_const_half`:
  concrete non-vacuity and sharpness witnesses.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Cut Distance Between Matrix Graphons and Step Graphons -/

section MatrixAndStep

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma abs_overlayDiff_ofMatrix_le_indicator
    {κ : Type*} [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    {ν₁ ν₂ : Measure κ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (π : Measure (κ × κ)) (b : κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ s t, b s t = b t s) (z : (κ × κ) × (κ × κ)) :
    |overlayDiff (Graphon.ofMatrix ν₁ b hb) (Graphon.ofMatrix ν₂ b hb) π z.1 z.2| ≤
      (((Set.diagonal κ)ᶜ ×ˢ (Set.univ : Set (κ × κ))) ∪
        ((Set.univ : Set (κ × κ)) ×ˢ (Set.diagonal κ)ᶜ)).indicator
          (1 : ((κ × κ) × (κ × κ)) → ℝ) z := by
  by_cases hz : z ∈ ((Set.diagonal κ)ᶜ ×ˢ (Set.univ : Set (κ × κ))) ∪
      ((Set.univ : Set (κ × κ)) ×ˢ (Set.diagonal κ)ᶜ)
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    exact abs_overlayDiff_apply_le_one _ _ _ _ _
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or,
      Set.mem_compl_iff, not_not, Set.mem_diagonal_iff] at hz
    rw [overlayDiff_apply, Graphon.ofMatrix_apply, Graphon.ofMatrix_apply, hz.1, hz.2, sub_self,
      abs_zero]

private lemma add_sub_two_mul_min_eq_abs_sub (x y : ℝ) :
    x + y - 2 * min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- **Sharp $\ell_1$ vertex-weight stability for matrix graphons**: for any symmetric `[0, 1]`
matrix `b` on a finite measurable singleton carrier `κ` and probability measures `ν₁, ν₂` on `κ`,
the cut distance between `Graphon.ofMatrix ν₁ b hb` and `Graphon.ofMatrix ν₂ b hb` is at most
`∑ s, |ν₁.real {s} - ν₂.real {s}|`. -/
theorem cutDist_ofMatrix_le_sum_abs_measureReal_sub
    {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (ν₁ ν₂ : Measure κ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (b : κ → κ → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s) :
    cutDist (Graphon.ofMatrix ν₁ b hb) (Graphon.ofMatrix ν₂ b hb) ≤
      ∑ s : κ, |ν₁.real {s} - ν₂.real {s}| := by
  classical
  set π_diag : Measure (κ × κ) :=
    ∑ s : κ, min (ν₁ {s}) (ν₂ {s}) • Measure.dirac (s, s)
  have hπ_apply : ∀ E : Set (κ × κ), MeasurableSet E →
      π_diag E = ∑ s : κ, if (s, s) ∈ E then min (ν₁ {s}) (ν₂ {s}) else 0 := by
    intro E hE
    rw [measure_finset_sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE, Set.indicator_apply, Pi.one_apply,
      mul_ite, mul_one, mul_zero]
  have hmarg_le : ∀ (ν : Measure κ) (hle : ∀ x : κ, min (ν₁ {x}) (ν₂ {x}) ≤ ν {x})
      (A : Set κ), MeasurableSet A →
      (∑ s : κ, if s ∈ A then min (ν₁ {s}) (ν₂ {s}) else 0) ≤ ν A := by
    intro ν hle A _
    calc
      (∑ x : κ, if x ∈ A then min (ν₁ {x}) (ν₂ {x}) else 0)
          ≤ ∑ x ∈ Finset.univ.filter (· ∈ A), ν {x} := by
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum fun x _ ↦ hle x
      _ = ν (⋃ x ∈ Finset.univ.filter (· ∈ A), ({x} : Set κ)) := by
            rw [measure_biUnion_finset
              (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
              (fun x _ ↦ measurableSet_singleton x)]
      _ ≤ ν A := measure_mono fun x hx ↦ by
            simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_singleton_iff] at hx
            rcases hx with ⟨y, hy, rfl⟩
            exact hy
  have hfst : π_diag.fst ≤ ν₁ := Measure.le_iff.mpr fun A hA ↦ by
    rw [Measure.fst_apply hA, hπ_apply _ (measurable_fst hA)]
    exact hmarg_le ν₁ (fun x ↦ min_le_left _ _) A hA
  have hsnd : π_diag.snd ≤ ν₂ := Measure.le_iff.mpr fun A hA ↦ by
    rw [Measure.snd_apply hA, hπ_apply _ (measurable_snd hA)]
    exact hmarg_le ν₂ (fun x ↦ min_le_right _ _) A hA
  have hmass : ν₁ Set.univ = ν₂ Set.univ := by rw [measure_univ, measure_univ]
  obtain ⟨ρ, _, hπ, hρ_univ⟩ := TauCeti.exists_isCoupling_add_of_le_marginals hmass hfst hsnd
  set π : Measure (κ × κ) := π_diag + ρ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hdiag_compl : π_diag (Set.diagonal κ)ᶜ = 0 := by
    rw [hπ_apply _ MeasurableSet.of_discrete]
    simp
  have hπ_compl : π (Set.diagonal κ)ᶜ ≤ ρ Set.univ := by
    rw [add_apply, hdiag_compl, zero_add]
    exact measure_mono (Set.subset_univ _)
  set B : Set ((κ × κ) × (κ × κ)) :=
    ((Set.diagonal κ)ᶜ ×ˢ (Set.univ : Set (κ × κ))) ∪
      ((Set.univ : Set (κ × κ)) ×ˢ (Set.diagonal κ)ᶜ)
  have hBmeas : MeasurableSet B := MeasurableSet.of_discrete
  have hint : Integrable (fun z : (κ × κ) × (κ × κ) ↦
      |overlayDiff (Graphon.ofMatrix ν₁ b hb) (Graphon.ofMatrix ν₂ b hb) π z.1 z.2|)
      (π.prod π) :=
    (SymmKernel.integrable_uncurry _).abs
  have hcut : cutDist (Graphon.ofMatrix ν₁ b hb) (Graphon.ofMatrix ν₂ b hb) ≤
      2 * (ρ Set.univ).toReal := by
    refine (cutDist_le _ _ hπ).trans ((cutNorm_le_integral_abs _ _).trans ?_)
    calc
      ∫ z, |overlayDiff (Graphon.ofMatrix ν₁ b hb) (Graphon.ofMatrix ν₂ b hb) π z.1 z.2|
          ∂(π.prod π)
          ≤ ∫ z, B.indicator (1 : ((κ × κ) × (κ × κ)) → ℝ) z ∂(π.prod π) :=
            integral_mono hint ((integrable_const (1 : ℝ)).indicator hBmeas)
              (abs_overlayDiff_ofMatrix_le_indicator π b hb)
      _ = (π.prod π).real B := integral_indicator_one hBmeas
      _ ≤ 2 * (ρ Set.univ).toReal := by
            rw [measureReal_def]
            have hfin : (2 : ℝ≥0∞) * ρ Set.univ ≠ ⊤ := by
              refine ENNReal.mul_ne_top (by simp) ?_
              rw [hρ_univ, measure_univ]
              exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
            have hle : (π.prod π) B ≤ 2 * ρ Set.univ :=
              (Measure.prod_self_union_le_two_mul π _).trans (by gcongr)
            exact (ENNReal.toReal_mono hfin hle).trans_eq (by simp [ENNReal.toReal_mul])
  refine hcut.trans_eq ?_
  have hπ_univ : π_diag Set.univ = ∑ s : κ, min (ν₁ {s}) (ν₂ {s}) := by
    rw [hπ_apply _ MeasurableSet.univ]
    simp
  have hπ_le_one : π_diag Set.univ ≤ 1 := by
    calc
      π_diag Set.univ = ∑ s : κ, min (ν₁ {s}) (ν₂ {s}) := hπ_univ
      _ ≤ ∑ s : κ, ν₁ {s} := Finset.sum_le_sum fun s _ ↦ min_le_left _ _
      _ = 1 := ν₁.sum_singleton_eq_one
  have hρ_real : (ρ Set.univ).toReal = 1 - ∑ s : κ, min (ν₁.real {s}) (ν₂.real {s}) := by
    rw [hρ_univ, measure_univ, ENNReal.toReal_sub_of_le hπ_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, hπ_univ,
      ENNReal.toReal_sum fun s _ ↦ ne_top_of_le_ne_top (measure_ne_top ν₁ {s}) (min_le_left _ _)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [measureReal_def]
    rcases le_total (ν₁ {s}) (ν₂ {s}) with h | h
    · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono (measure_ne_top ν₂ {s}) h)]
    · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono (measure_ne_top ν₁ {s}) h)]
  have hsum₁ : ∑ s : κ, ν₁.real {s} = 1 := by
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum fun s _ ↦ measure_ne_top ν₁ {s}, ν₁.sum_singleton_eq_one,
      ENNReal.toReal_one]
  have hsum₂ : ∑ s : κ, ν₂.real {s} = 1 := by
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum fun s _ ↦ measure_ne_top ν₂ {s}, ν₂.sum_singleton_eq_one,
      ENNReal.toReal_one]
  calc
    2 * (ρ Set.univ).toReal
        = 2 * (1 - ∑ s : κ, min (ν₁.real {s}) (ν₂.real {s})) := by rw [hρ_real]
    _ = (∑ s : κ, ν₁.real {s}) + (∑ s : κ, ν₂.real {s}) -
          2 * ∑ s : κ, min (ν₁.real {s}) (ν₂.real {s}) := by
            rw [hsum₁, hsum₂]
            ring
    _ = ∑ s : κ, (ν₁.real {s} + ν₂.real {s} - 2 * min (ν₁.real {s}) (ν₂.real {s})) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ s : κ, |ν₁.real {s} - ν₂.real {s}| :=
          Finset.sum_congr rfl fun s _ ↦ add_sub_two_mul_min_eq_abs_sub _ _

/-- **Cut-distance bound for pullbacks of a common matrix**: pulling back a symmetric `[0, 1]`
matrix `b` on `Fin r` along measurable maps `g₁ : Ω₁ → Fin r` and `g₂ : Ω₂ → Fin r` (with
arbitrary probability measures `ν₁, ν₂` on `Fin r`) changes the graphon in cut distance by at most
the $\ell_1$ discrepancy of the fiber measures. -/
theorem cutDist_comap_ofMatrix_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r : ℕ} {g₁ : Ω₁ → Fin r} {g₂ : Ω₂ → Fin r}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (ν₁ ν₂ : Measure (Fin r)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s) :
    cutDist ((Graphon.ofMatrix ν₁ b hb).comap g₁ hg₁ μ₁)
        ((Graphon.ofMatrix ν₂ b hb).comap g₂ hg₂ μ₂) ≤
      ∑ s : Fin r, |μ₁.real (g₁ ⁻¹' {s}) - μ₂.real (g₂ ⁻¹' {s})| := by
  have : IsProbabilityMeasure (μ₁.map g₁) :=
    ⟨by rw [Measure.map_apply hg₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₂.map g₂) :=
    ⟨by rw [Measure.map_apply hg₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp₁ : MeasurePreserving g₁ μ₁ (μ₁.map g₁) := ⟨hg₁, rfl⟩
  have hmp₂ : MeasurePreserving g₂ μ₂ (μ₂.map g₂) := ⟨hg₂, rfl⟩
  have heq₁ : (Graphon.ofMatrix ν₁ b hb).comap g₁ hg₁ μ₁ =
      (Graphon.ofMatrix (μ₁.map g₁) b hb).comap g₁ hg₁ μ₁ := by
    ext x y
    simp
  have heq₂ : (Graphon.ofMatrix ν₂ b hb).comap g₂ hg₂ μ₂ =
      (Graphon.ofMatrix (μ₂.map g₂) b hb).comap g₂ hg₂ μ₂ := by
    ext x y
    simp
  rw [heq₁, heq₂, cutDist_comap_right _ _ hmp₂, cutDist_comm, cutDist_comap_right _ _ hmp₁,
    cutDist_comm]
  refine (cutDist_ofMatrix_le_sum_abs_measureReal_sub (μ₁.map g₁) (μ₂.map g₂) b hb).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_measureReal_apply hg₁ (measurableSet_singleton s),
    map_measureReal_apply hg₂ (measurableSet_singleton s)]

private lemma uniformOn_univ_real_preimage_singleton {N r : ℕ}
    (φ : Fin N → Fin r) (s : Fin r) :
    (uniformOn (Set.univ : Set (Fin N))).real (φ ⁻¹' {s}) =
      ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) / (N : ℝ) := by
  classical
  have hset : φ ⁻¹' {s} = ((Finset.univ.filter fun i : Fin N ↦ φ i = s) : Set (Fin N)) := by
    ext i
    simp
  rw [measureReal_def, uniformOn_univ, hset, Measure.count_apply MeasurableSet.of_discrete,
    Set.encard_coe_eq_coe_finsetCard]
  simp [div_eq_inv_mul]

/-- **Cut distance between a finite vertex-assigned matrix pullback and a `stepGraphon`**:
for a measurable finite partition `P` of `(Ω, μ)` indexed via `e : P.parts ≃ Fin r` and a vertex
assignment `φ : Fin N → Fin r`, the cut distance between the finite matrix pullback along `φ` and
`stepGraphon P hP val hsymm` is at most the $\ell_1$ discrepancy between empirical vertex
proportions and the part measures of `P`. -/
theorem cutDist_comap_ofMatrix_stepGraphon_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r N : ℕ} [NeZero r] [NeZero N] (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ p ∈ P.parts, MeasurableSet p) (e : P.parts ≃ Fin r)
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ p q, val p q = val q p)
    (φ : Fin N → Fin r) :
    cutDist
        ((Graphon.ofMatrix (uniformOn Set.univ)
            (fun s t ↦ val (e.symm s) (e.symm t))
            (fun s t ↦ hsymm (e.symm s) (e.symm t))).comap
          φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N))))
        (stepGraphon (μ := μ) P hP val hsymm) ≤
      ∑ s : Fin r,
        |(((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) / (N : ℝ)) -
          μ.real ((e.symm s : P.parts) : Set Ω)| := by
  set ψ : Ω → Fin r := fun x ↦ e (P.indexedPartition.index x)
  have hpre : ∀ s : Fin r, ψ ⁻¹' {s} = ((e.symm s : P.parts) : Set Ω) := by
    intro s
    ext x
    simp only [ψ, Set.mem_preimage, Set.mem_singleton_iff, ← e.eq_symm_apply]
    exact P.indexedPartition.mem_iff_index_eq.symm
  have hψ : Measurable ψ := by
    refine measurable_to_countable' fun s ↦ ?_
    rw [hpre s]
    exact hP _ (e.symm s).property
  have hstep : stepGraphon (μ := μ) P hP val hsymm =
      (Graphon.ofMatrix (uniformOn Set.univ)
        (fun s t ↦ val (e.symm s) (e.symm t))
        (fun s t ↦ hsymm (e.symm s) (e.symm t))).comap ψ hψ μ := by
    ext x y
    rw [stepGraphon_apply P hP val hsymm (P.indexedPartition.mem_index x)
      (P.indexedPartition.mem_index y), Graphon.comap_apply, Graphon.ofMatrix_apply]
    simp [ψ]
  rw [hstep]
  refine (cutDist_comap_ofMatrix_le (measurable_of_finite φ) hψ
    (uniformOn Set.univ) (uniformOn Set.univ) _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [uniformOn_univ_real_preimage_singleton φ s, hpre s]

end MatrixAndStep

/-! ### 2. Hamming Distance to Cut Distance for Finite Graphs -/

section Hamming

/-- **Hamming bound for finite-graph graphons**: for two simple graphs `G` and `G₀` on `Fin N`
(`N ≠ 0`), the cut distance between their unit-interval graphons is bounded by the normalized
ordered-pair Hamming distance. -/
theorem cutDist_finiteGraphGraphon_le_hamming
    {N : ℕ} [NeZero N] (G G₀ : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel G₀.Adj] :
    cutDist (finiteGraphGraphon G) (finiteGraphGraphon G₀) ≤
      ((Finset.univ.filter fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card : ℝ) /
        ((N : ℝ) ^ 2) := by
  rw [finiteGraphGraphon_eq_comap G, finiteGraphGraphon_eq_comap G₀,
    cutDist_comap_right _ _ TauCeti.unitInterval.measurePreserving_cellFin, cutDist_comm,
    cutDist_comap_right _ _ TauCeti.unitInterval.measurePreserving_cellFin, cutDist_comm]
  refine (cutDist_le_cutNorm_sub _ _).trans ?_
  set K := (finiteGraphGraphonOnFin G).toSymmKernel - (finiteGraphGraphonOnFin G₀).toSymmKernel
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  refine cutNorm_le _ fun S _ T _ ↦ ?_
  rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset,
    SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin, abs_div, abs_of_pos hNsq]
  refine div_le_div_of_nonneg_right ?_ hNsq.le
  have hK : ∀ i j : Fin N, |K i j| = if G.Adj i j ≠ G₀.Adj i j then (1 : ℝ) else 0 := by
    intro i j
    simp only [K, SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply]
    by_cases h1 : G.Adj i j <;> by_cases h2 : G₀.Adj i j <;> simp [h1, h2]
  calc
    |∑ x ∈ S.toFinite.toFinset, ∑ y ∈ T.toFinite.toFinset, K x y|
        ≤ ∑ x ∈ S.toFinite.toFinset, |∑ y ∈ T.toFinite.toFinset, K x y| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S.toFinite.toFinset, ∑ y ∈ T.toFinite.toFinset, |K x y| :=
          Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S.toFinite.toFinset, ∑ y : Fin N, |K x y| :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ ↦ abs_nonneg _
    _ ≤ ∑ x : Fin N, ∑ y : Fin N, |K x y| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
            Finset.sum_nonneg fun y _ ↦ abs_nonneg _
    _ = ((Finset.univ.filter fun p : Fin N × Fin N ↦
          G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card : ℝ) := by
          simp_rw [hK, ← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, mul_one]

end Hamming

/-! ### 3. Coarse-Equitable Probabilistic Rounding of Fine Step Graphons -/

section EquitableRounding

private abbrev coinLaw (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun _ : Fin N × Fin N ↦ TauCeti.Probability.uniformMeasure 0 1

private def coinGraph {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (u : Fin N × Fin N → ℝ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ u (max i j, min i j) < (b (φ i) (φ j) : ℝ)
  symm := ⟨fun i j ⟨hne, hu⟩ ↦ ⟨hne.symm, by rwa [max_comm, min_comm, hb (φ j) (φ i)]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelCoinGraph {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (u : Fin N × Fin N → ℝ) : DecidableRel (coinGraph φ b hb u).Adj :=
  Classical.decRel _

private lemma coinLaw_integral_coinGraph_adj {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s) (i j : Fin N) :
    MeasurableSet {u : Fin N × Fin N → ℝ | (coinGraph φ b hb u).Adj i j} ∧
      ∫ u, (if (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) ∂coinLaw N =
        if i = j then 0 else (b (φ i) (φ j) : ℝ) := by
  by_cases hij : i = j
  · subst hij
    have hempty : {u : Fin N × Fin N → ℝ | (coinGraph φ b hb u).Adj i i} = ∅ := by
      ext u
      simp [coinGraph]
    refine ⟨by rw [hempty]; exact MeasurableSet.empty, ?_⟩
    have hzero : ∀ u : Fin N × Fin N → ℝ,
        (if (coinGraph φ b hb u).Adj i i then (1 : ℝ) else 0) = 0 := fun u ↦ by
      simp [coinGraph]
    simp_rw [hzero]
    simp
  · have hset : {u : Fin N × Fin N → ℝ | (coinGraph φ b hb u).Adj i j} =
        Function.eval (max i j, min i j) ⁻¹' Set.Iio (b (φ i) (φ j) : ℝ) := by
      ext u
      simp [coinGraph, hij]
    have hmeas : MeasurableSet {u : Fin N × Fin N → ℝ | (coinGraph φ b hb u).Adj i j} := by
      rw [hset]
      exact measurable_pi_apply (max i j, min i j) measurableSet_Iio
    refine ⟨hmeas, ?_⟩
    have hind : (fun u : Fin N × Fin N → ℝ ↦
          if (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) =
        {u | (coinGraph φ b hb u).Adj i j}.indicator 1 := by
      ext u
      simp [Set.indicator_apply]
    rw [hind, integral_indicator_one hmeas, ite_eq_right hij, hset, measureReal_def,
      (measurePreserving_eval _ (max i j, min i j)).measure_preimage
        measurableSet_Iio.nullMeasurableSet,
      TauCeti.Probability.uniformMeasure_Iio zero_lt_one (b (φ i) (φ j)).property.2]
    simp [(b (φ i) (φ j)).property.1]

private def rectCoinCount {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (S T : Finset (Fin N)) (u : Fin N × Fin N → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, if (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0

private def rectOffDiagWeight {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (S T : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, if i = j then 0 else (b (φ i) (φ j) : ℝ)

private lemma abs_rectCoinCount_sub_le {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (S T : Finset (Fin N)) (p : Fin N × Fin N) (u u' : Fin N × Fin N → ℝ)
    (huu' : ∀ q, q ≠ p → u q = u' q) :
    |rectCoinCount φ b hb S T u - rectCoinCount φ b hb S T u'| ≤ 2 := by
  classical
  set d : Fin N × Fin N → ℝ := fun q ↦
    (if (coinGraph φ b hb u).Adj q.1 q.2 then 1 else 0) -
      (if (coinGraph φ b hb u').Adj q.1 q.2 then 1 else 0)
  have hd0 : ∀ q, q ≠ p → q ≠ p.swap → d q = 0 := by
    intro q hp hs
    have hq : (max q.1 q.2, min q.1 q.2) ≠ p := by
      rintro rfl
      rcases le_total q.1 q.2 with h | h
      · exact hs (by simp [max_eq_right h, min_eq_left h])
      · exact hp (by simp [max_eq_left h, min_eq_right h])
    have hadj_eq : (coinGraph φ b hb u).Adj q.1 q.2 ↔ (coinGraph φ b hb u').Adj q.1 q.2 := by
      simp [coinGraph, huu' _ hq]
    by_cases h1 : (coinGraph φ b hb u).Adj q.1 q.2
    · have h2 : (coinGraph φ b hb u').Adj q.1 q.2 := hadj_eq.mp h1
      simp [d, h1, h2]
    · have h2 : ¬ (coinGraph φ b hb u').Adj q.1 q.2 := fun h ↦ h1 (hadj_eq.mpr h)
      simp [d, h1, h2]
  have hd1 : ∀ q, |d q| ≤ 1 := by
    intro q
    simp only [d]
    split_ifs <;> norm_num
  have hsum : rectCoinCount φ b hb S T u - rectCoinCount φ b hb S T u' =
      ∑ q ∈ S ×ˢ T, d q := by
    simp only [rectCoinCount, ← Finset.sum_sub_distrib, Finset.sum_product, d]
  rw [hsum]
  calc
    |∑ q ∈ S ×ˢ T, d q| ≤ ∑ q ∈ S ×ˢ T, |d q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin N × Fin N, |d q| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    _ = ∑ q ∈ ({p, p.swap} : Finset (Fin N × Fin N)), |d q| := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          rw [hd0 q hq.1 hq.2, abs_zero]
    _ ≤ ∑ _q ∈ ({p, p.swap} : Finset (Fin N × Fin N)), (1 : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ hd1 q
    _ ≤ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_two

private lemma coinLaw_rectCoinCount_tail {N r : ℕ} (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (S T : Finset (Fin N)) {s : ℝ} (hs : 0 ≤ s) :
    (coinLaw N).real
        {u | s ≤ |rectCoinCount φ b hb S T u - rectOffDiagWeight φ b S T|} ≤
      2 * Real.exp (-s ^ 2 / (2 * (N : ℝ) ^ 2)) := by
  have hadj := coinLaw_integral_coinGraph_adj φ b hb
  have hind : ∀ i j : Fin N,
      (fun u : Fin N × Fin N → ℝ ↦ if (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) =
        {u | (coinGraph φ b hb u).Adj i j}.indicator 1 := fun i j ↦ by
    ext u
    simp [Set.indicator_apply]
  have hf : Measurable (rectCoinCount φ b hb S T) := by
    refine Finset.measurable_sum S fun i _ ↦ Finset.measurable_sum T fun j _ ↦ ?_
    rw [hind i j]
    exact measurable_const.indicator (hadj i j).1
  have hint : ∀ i j : Fin N, Integrable
      (fun u ↦ if (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) (coinLaw N) := fun i j ↦ by
    rw [hind i j]
    exact (integrable_const 1).indicator (hadj i j).1
  have hmean : ∫ u, rectCoinCount φ b hb S T u ∂coinLaw N = rectOffDiagWeight φ b S T := by
    simp only [rectCoinCount, rectOffDiagWeight]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ (hadj i j).2
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : Fin N × Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)
    (rectCoinCount φ b hb S T) hf (fun _ ↦ 2)
    (abs_rectCoinCount_sub_le φ b hb S T)
  rw [hmean] at hsub
  have hσ : ((∑ _ : Fin N × Fin N, (2 : ℝ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Finset.card_univ, Fintype.card_prod, sq]
    ring
  have h₁ := (hsub.measure_ge_le hs).trans_eq (by rw [hσ])
  have h₂ := (hsub.neg.measure_ge_le hs).trans_eq (by rw [hσ])
  calc
    (coinLaw N).real {u | s ≤ |rectCoinCount φ b hb S T u - rectOffDiagWeight φ b S T|}
        ≤ (coinLaw N).real ({u | s ≤ rectCoinCount φ b hb S T u - rectOffDiagWeight φ b S T} ∪
            {u | s ≤ (-fun u ↦ rectCoinCount φ b hb S T u - rectOffDiagWeight φ b S T) u}) := by
          refine measureReal_mono fun u (hu : s ≤ |rectCoinCount φ b hb S T u - _|) ↦ ?_
          rcases le_abs'.mp hu with h | h
          · exact Or.inr (by simp only [Pi.neg_apply, Set.mem_ofPred_eq]; linarith)
          · exact Or.inl h
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-s ^ 2 / (2 * (N : ℝ) ^ 2)) := by linarith

private lemma coinLaw_cutDist_tail {N r : ℕ} [NeZero N] [NeZero r] (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    {ε : ℝ} (hε : 1 ≤ ε * (N : ℝ)) :
    (coinLaw N).real {u | ε ≤ cutDist (finiteGraphGraphon (coinGraph φ b hb u))
        ((Graphon.ofMatrix (uniformOn Set.univ) b hb).comap
          φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N))))} ≤
      2 * 4 ^ N * Real.exp (-(ε * (N : ℝ) - 1) ^ 2 / 2) := by
  classical
  set W_disc := (Graphon.ofMatrix (uniformOn Set.univ) b hb).comap
    φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N)))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hs : 0 ≤ (N : ℝ) * (ε * (N : ℝ) - 1) := mul_nonneg hNpos.le (by linarith)
  have hexp : -((N : ℝ) * (ε * (N : ℝ) - 1)) ^ 2 / (2 * (N : ℝ) ^ 2) =
      -(ε * (N : ℝ) - 1) ^ 2 / 2 := by
    field_simp
  have hincl : {u | ε ≤ cutDist (finiteGraphGraphon (coinGraph φ b hb u)) W_disc} ⊆
      ⋃ ST : Finset (Fin N) × Finset (Fin N),
        {u | (N : ℝ) * (ε * (N : ℝ) - 1) ≤
          |rectCoinCount φ b hb ST.1 ST.2 u - rectOffDiagWeight φ b ST.1 ST.2|} := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu
    rw [finiteGraphGraphon_eq_comap, cutDist_comm,
      cutDist_comap_right _ _ TauCeti.unitInterval.measurePreserving_cellFin, cutDist_comm] at hu
    obtain ⟨S, T, hST⟩ := exists_cutNorm_eq_abs_rectIntegral _
      ((finiteGraphGraphonOnFin (coinGraph φ b hb u)).toSymmKernel - W_disc.toSymmKernel)
    have hle := (hu.trans (cutDist_le_cutNorm_sub _ _)).trans_eq hST
    rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset,
      SymmKernel.rectIntegral_uniformOn_univ, abs_div, Fintype.card_fin, abs_of_pos hNsq,
      le_div_iff₀ hNsq] at hle
    set Sf := S.toFinite.toFinset
    set Tf := T.toFinite.toFinset
    refine Set.mem_iUnion.mpr ⟨(Sf, Tf), ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdiag : |(∑ i ∈ Sf, ∑ j ∈ Tf,
          ((finiteGraphGraphonOnFin (coinGraph φ b hb u)).toSymmKernel - W_disc.toSymmKernel) i j) -
        (rectCoinCount φ b hb Sf Tf u - rectOffDiagWeight φ b Sf Tf)| ≤ N := by
      have heq : (∑ i ∈ Sf, ∑ j ∈ Tf,
            ((finiteGraphGraphonOnFin (coinGraph φ b hb u)).toSymmKernel -
              W_disc.toSymmKernel) i j) -
          (rectCoinCount φ b hb Sf Tf u - rectOffDiagWeight φ b Sf Tf) =
          -∑ i ∈ Sf, ∑ j ∈ Tf, if i = j then (b (φ i) (φ j) : ℝ) else 0 := by
        simp only [rectCoinCount, rectOffDiagWeight, W_disc, SymmKernel.coe_sub, Pi.sub_apply,
          Graphon.coe_toSymmKernel, finiteGraphGraphonOnFin_apply, Graphon.comap_apply,
          Graphon.ofMatrix_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [heq, abs_neg]
      calc
        |∑ i ∈ Sf, ∑ j ∈ Tf, if i = j then (b (φ i) (φ j) : ℝ) else 0|
            ≤ ∑ i ∈ Sf, ∑ j ∈ Tf, if i = j then (1 : ℝ) else 0 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              split_ifs
              · rw [abs_of_nonneg (b (φ i) (φ j)).property.1]
                exact (b (φ i) (φ j)).property.2
              · simp
        _ ≤ ∑ _i ∈ Sf, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [Finset.sum_ite_eq]
              split_ifs <;> norm_num
        _ ≤ N := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast (Finset.card_le_univ Sf).trans_eq (Fintype.card_fin N)
    have htri := abs_sub_abs_le_abs_sub
      (∑ i ∈ Sf, ∑ j ∈ Tf,
        ((finiteGraphGraphonOnFin (coinGraph φ b hb u)).toSymmKernel - W_disc.toSymmKernel) i j)
      (rectCoinCount φ b hb Sf Tf u - rectOffDiagWeight φ b Sf Tf)
    have hmul : (N : ℝ) * (ε * (N : ℝ) - 1) = ε * (N : ℝ) ^ 2 - N := by ring
    linarith
  have hcard : Fintype.card (Finset (Fin N) × Finset (Fin N)) = 4 ^ N := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  calc
    (coinLaw N).real {u | ε ≤ cutDist (finiteGraphGraphon (coinGraph φ b hb u)) W_disc}
        ≤ (coinLaw N).real (⋃ ST : Finset (Fin N) × Finset (Fin N),
            {u | (N : ℝ) * (ε * (N : ℝ) - 1) ≤
              |rectCoinCount φ b hb ST.1 ST.2 u - rectOffDiagWeight φ b ST.1 ST.2|}) :=
          measureReal_mono hincl
    _ ≤ ∑ ST : Finset (Fin N) × Finset (Fin N),
          (coinLaw N).real {u | (N : ℝ) * (ε * (N : ℝ) - 1) ≤
            |rectCoinCount φ b hb ST.1 ST.2 u - rectOffDiagWeight φ b ST.1 ST.2|} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ST : Finset (Fin N) × Finset (Fin N),
          2 * Real.exp (-(ε * (N : ℝ) - 1) ^ 2 / 2) :=
          Finset.sum_le_sum fun ST _ ↦
            (coinLaw_rectCoinCount_tail φ b hb ST.1 ST.2 hs).trans_eq (by rw [hexp])
    _ = 2 * 4 ^ N * Real.exp (-(ε * (N : ℝ) - 1) ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          push_cast
          ring

private def coarseDegCount {N r m : ℕ} (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (i : Fin N) (c : Fin m) (u : Fin N × Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, if coarse (φ j) = c ∧ (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0

private def coarseDegMean {N r m : ℕ} (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (i : Fin N) (c : Fin m) : ℝ :=
  ∑ j : Fin N, if coarse (φ j) = c ∧ i ≠ j then (b (φ i) (φ j) : ℝ) else 0

private lemma abs_coarseDegCount_sub_le {N r m : ℕ} (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (i : Fin N) (c : Fin m) (p : Fin N × Fin N) (u u' : Fin N × Fin N → ℝ)
    (huu' : ∀ q, q ≠ p → u q = u' q) :
    |coarseDegCount coarse φ b hb i c u - coarseDegCount coarse φ b hb i c u'| ≤
      if p.1 = i ∨ p.2 = i then 1 else 0 := by
  classical
  set d : Fin N → ℝ := fun j ↦
    (if coarse (φ j) = c ∧ (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) -
      (if coarse (φ j) = c ∧ (coinGraph φ b hb u').Adj i j then (1 : ℝ) else 0)
  have hd_zero_of_ne : ∀ j : Fin N, (max i j, min i j) ≠ p → d j = 0 := by
    intro j hne
    have hadj_eq : (coinGraph φ b hb u).Adj i j ↔ (coinGraph φ b hb u').Adj i j := by
      simp [coinGraph, huu' _ hne]
    by_cases hc : coarse (φ j) = c
    · by_cases h1 : (coinGraph φ b hb u).Adj i j
      · have h2 : (coinGraph φ b hb u').Adj i j := hadj_eq.mp h1
        simp [d, hc, h1, h2]
      · have h2 : ¬ (coinGraph φ b hb u').Adj i j := fun h ↦ h1 (hadj_eq.mpr h)
        simp [d, hc, h1, h2]
    · simp [d, hc]
  have hsum : coarseDegCount coarse φ b hb i c u - coarseDegCount coarse φ b hb i c u' =
      ∑ j : Fin N, d j := by
    simp only [coarseDegCount, ← Finset.sum_sub_distrib, d]
  rw [hsum]
  split_ifs with hp
  · by_cases hex : ∃ j : Fin N, (max i j, min i j) = p
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : Fin N, j ≠ j₀ → d j = 0 := by
        intro j hj
        refine hd_zero_of_ne j fun hjp ↦ hj ?_
        have hadd₁ : (i : ℕ) + (j : ℕ) = (p.1 : ℕ) + (p.2 : ℕ) := by
          rw [← hjp]
          rcases le_total i j with h | h
          · simp [max_eq_right h, min_eq_left h, Nat.add_comm]
          · simp [max_eq_left h, min_eq_right h]
        have hadd₂ : (i : ℕ) + (j₀ : ℕ) = (p.1 : ℕ) + (p.2 : ℕ) := by
          rw [← hj₀]
          rcases le_total i j₀ with h | h
          · simp [max_eq_right h, min_eq_left h, Nat.add_comm]
          · simp [max_eq_left h, min_eq_right h]
        exact Fin.ext (by omega)
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ huniq j hj)
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp only [d]
      split_ifs <;> norm_num
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ hd_zero_of_ne j (hex j), abs_zero]
      norm_num
  · have hno : ∀ j : Fin N, (max i j, min i j) ≠ p := by
      intro j hjp
      apply hp
      rw [← hjp]
      rcases le_total i j with h | h
      · exact Or.inr (min_eq_left h)
      · exact Or.inl (max_eq_left h)
    rw [Finset.sum_eq_zero fun j _ ↦ hd_zero_of_ne j (hno j), abs_zero]

private lemma coinLaw_coarseDeg_tail {N r m : ℕ} [NeZero N]
    (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (i : Fin N) (c : Fin m) {η : ℝ} (hη : 0 ≤ η) :
    (coinLaw N).real
        {u | η * (N : ℝ) ≤
          |coarseDegCount coarse φ b hb i c u - coarseDegMean coarse φ b i c|} ≤
      2 * Real.exp (-η ^ 2 * (N : ℝ)) := by
  classical
  have hadj := coinLaw_integral_coinGraph_adj φ b hb
  have hterm_eq : ∀ j : Fin N,
      (fun u : Fin N × Fin N → ℝ ↦
          if coarse (φ j) = c ∧ (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0) =
        if coarse (φ j) = c then
          {u | (coinGraph φ b hb u).Adj i j}.indicator 1
        else 0 := by
    intro j
    ext u
    by_cases hcj : coarse (φ j) = c <;> simp [hcj, Set.indicator_apply]
  have hf : Measurable (coarseDegCount coarse φ b hb i c) := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    rw [hterm_eq j]
    split_ifs
    · exact measurable_const.indicator (hadj i j).1
    · exact measurable_const
  have hint : ∀ j : Fin N, Integrable
      (fun u ↦ if coarse (φ j) = c ∧ (coinGraph φ b hb u).Adj i j then (1 : ℝ) else 0)
      (coinLaw N) := fun j ↦ by
    rw [hterm_eq j]
    split_ifs
    · exact (integrable_const 1).indicator (hadj i j).1
    · exact integrable_zero _ _ _
  have hmean : ∫ u, coarseDegCount coarse φ b hb i c u ∂coinLaw N =
      coarseDegMean coarse φ b i c := by
    simp only [coarseDegCount, coarseDegMean]
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcj : coarse (φ j) = c
    · simp only [hcj, true_and]
      rw [(hadj i j).2]
      by_cases hij : i = j <;> simp [hij]
    · simp [hcj]
  set osc : Fin N × Fin N → ℝ := fun p ↦ if p.1 = i ∨ p.2 = i then 1 else 0
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : Fin N × Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)
    (coarseDegCount coarse φ b hb i c) hf osc
    (abs_coarseDegCount_sub_le coarse φ b hb i c)
  rw [hmean] at hsub
  set v : ℝ≥0 := ∑ p : Fin N × Fin N, (osc p).toNNReal ^ 2 / 4
  have hv_real : (v : ℝ) =
      ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card : ℝ) / 4 := by
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four
      (fun p ↦ by simp only [osc]; split_ifs <;> norm_num)]
    have hsq : ∀ p : Fin N × Fin N, (osc p / 2) ^ 2 =
        if p.1 = i ∨ p.2 = i then (1 / 4 : ℝ) else 0 := fun p ↦ by
      simp only [osc]
      split_ifs <;> norm_num
    simp_rw [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_pos : 1 ≤ (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card :=
    Finset.card_pos.mpr ⟨(i, i), by simp⟩
  have hcard_le : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card ≤
      2 * N := by
    have hsub_fin : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i) ⊆
        (({i} : Finset (Fin N)) ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ ({i} : Finset (Fin N))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, and_true, true_and] at hp ⊢
      exact hp
    calc
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card
          ≤ ((({i} : Finset (Fin N)) ×ˢ Finset.univ) ∪
              (Finset.univ ×ˢ ({i} : Finset (Fin N)))).card := Finset.card_le_card hsub_fin
      _ ≤ (({i} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).card +
            ((Finset.univ : Finset (Fin N)) ×ˢ ({i} : Finset (Fin N))).card :=
            Finset.card_union_le _ _
      _ = 2 * N := by
            simp
            omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    rw [hv_real]
    have : (1 : ℝ) ≤ (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card := by
      exact_mod_cast hcard_pos
    linarith
  have htwo_v_le : 2 * (v : ℝ) ≤ (N : ℝ) := by
    rw [hv_real]
    have : ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i).card : ℝ) ≤
        2 * (N : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hs_nonneg : 0 ≤ η * (N : ℝ) := by positivity
  have hexp_le : Real.exp (-(η * (N : ℝ)) ^ 2 / (2 * (v : ℝ))) ≤
      Real.exp (-η ^ 2 * (N : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (η * (N : ℝ)) ^ 2 / (N : ℝ) ≤ (η * (N : ℝ)) ^ 2 / (2 * (v : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) htwo_v_le
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hsimp : (η * (N : ℝ)) ^ 2 / (N : ℝ) = η ^ 2 * (N : ℝ) := by
      field_simp
    rw [neg_div, neg_mul, ← hsimp]
    exact neg_le_neg hdiv
  have h₁ := (hsub.measure_ge_le hs_nonneg).trans hexp_le
  have h₂ := (hsub.neg.measure_ge_le hs_nonneg).trans hexp_le
  calc
    (coinLaw N).real {u | η * (N : ℝ) ≤
        |coarseDegCount coarse φ b hb i c u - coarseDegMean coarse φ b i c|}
        ≤ (coinLaw N).real
            ({u | η * (N : ℝ) ≤
                coarseDegCount coarse φ b hb i c u - coarseDegMean coarse φ b i c} ∪
              {u | η * (N : ℝ) ≤
                (-fun u ↦ coarseDegCount coarse φ b hb i c u -
                  coarseDegMean coarse φ b i c) u}) := by
          refine measureReal_mono fun u (hu : η * (N : ℝ) ≤ |coarseDegCount _ _ _ _ _ _ _ - _|) ↦ ?_
          rcases le_abs'.mp hu with h | h
          · exact Or.inr (by simp only [Pi.neg_apply, Set.mem_ofPred_eq]; linarith)
          · exact Or.inl h
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-η ^ 2 * (N : ℝ)) := by linarith

private lemma tendsto_two_mul_four_pow_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ 2 * 4 ^ N * Real.exp (-(a * (N : ℝ) - 1) ^ 2 / 2)) atTop (𝓝 0) := by
  have hexp : ∀ N : ℕ, 2 * 4 ^ N * Real.exp (-(a * (N : ℝ) - 1) ^ 2 / 2) =
      2 * Real.exp ((N : ℝ) * (Real.log 4 + a - a ^ 2 / 2 * (N : ℝ)) + -(1 / 2)) := fun N ↦ by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_natCast_mul, mul_assoc,
      ← Real.exp_add, Real.log_exp]
    ring_nf
  simp_rw [hexp]
  have hlin : Tendsto (fun N : ℕ ↦ Real.log 4 + a - a ^ 2 / 2 * (N : ℝ)) atTop atBot := by
    have h := tendsto_atBot_add_const_left atTop (Real.log 4 + a)
      (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < a ^ 2 / 2)))
    refine h.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    ring
  have hexpo := tendsto_atBot_add_const_right atTop (-(1 / 2))
    (tendsto_natCast_atTop_atTop.atTop_mul_atBot₀ hlin)
  simpa using (Real.tendsto_exp_atBot.comp hexpo).const_mul 2

private lemma tendsto_coarseDeg_union_tail (m : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) * (m : ℝ) * Real.exp (-η ^ 2 * (N : ℝ))) atTop (𝓝 0) := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hcast : Tendsto (fun N : ℕ ↦ η ^ 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη2
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcast
  have hmul := hbase.const_mul (2 * (m : ℝ) / η ^ 2)
  rw [mul_zero] at hmul
  refine hmul.congr fun N ↦ ?_
  simp only [Function.comp_apply, pow_one]
  have hne : η ^ 2 ≠ 0 := hη2.ne'
  field_simp

private def fiberSigmaEquiv {N m : ℕ} (ψ : Fin N → Fin m) :
    Fin N ≃ Σ a : Fin m, Fin (Finset.univ.filter fun i : Fin N ↦ ψ i = a).card :=
  (Equiv.sigmaFiberEquiv ψ).symm.trans
    (Equiv.sigmaCongrRight fun a ↦
      Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype]))

private lemma fiberSigmaEquiv_fst {N m : ℕ} (ψ : Fin N → Fin m) (i : Fin N) :
    (fiberSigmaEquiv ψ i).1 = ψ i := rfl

private lemma exists_equitable_fin_of_block_sizes_le {N m : ℕ} (ψ : Fin N → Fin m)
    (D : Matrix (Fin m) (Fin m) ℕ)
    (hdiag : ∀ a : Fin m,
      Even ((Finset.univ.filter fun i : Fin N ↦ ψ i = a).card * D a a) ∧
        D a a < (Finset.univ.filter fun i : Fin N ↦ ψ i = a).card)
    (hoff : ∀ a c : Fin m, a ≠ c →
      D a c ≤ (Finset.univ.filter fun i : Fin N ↦ ψ i = c).card)
    (hsym : ∀ a c : Fin m,
      (Finset.univ.filter fun i : Fin N ↦ ψ i = a).card * D a c =
        (Finset.univ.filter fun i : Fin N ↦ ψ i = c).card * D c a)
    (G₀ : SimpleGraph (Fin N)) [DecidableRel G₀.Adj] :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      Matrix.IsEquitablePartition ψ (fun a c ↦ (D a c : ℝ)) (G.adjMatrix ℝ) ∧
      ((Finset.univ.filter fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card : ℝ) ≤
        5 * ∑ i : Fin N, ∑ c : Fin m,
          |((Finset.univ.filter fun j : Fin N ↦ ψ j = c ∧ G₀.Adj i j).card : ℝ) -
            (D (ψ i) c : ℝ)| := by
  classical
  set V_sig := Σ a : Fin m, Fin (Finset.univ.filter fun i : Fin N ↦ ψ i = a).card
  set α : Fin N ≃ V_sig := fiberSigmaEquiv ψ
  set G₀_sig : SimpleGraph V_sig := G₀.comap α.symm
  obtain ⟨G_sig, _, hG_eq_sig, hG_ham_sig⟩ :=
    SimpleGraph.exists_equitable_of_block_sizes_le hdiag hoff hsym G₀_sig
  set G : SimpleGraph (Fin N) := G_sig.comap α
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro i c
    have hrow := hG_eq_sig (α i) c
    rw [fiberSigmaEquiv_fst] at hrow
    rw [← hrow]
    refine Finset.sum_bij (fun j _ ↦ α j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact α.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hψy : ψ (α.symm y) = c :=
        (congrArg Sigma.fst (α.apply_symm_apply y)).trans hy
      exact ⟨α.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψy⟩, α.apply_symm_apply y⟩
    · intro j _
      simp [G, SimpleGraph.adjMatrix_apply]
  · have hham_eq :
        (Finset.univ.filter fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card =
          (Finset.univ.filter fun p : V_sig × V_sig ↦
            G_sig.Adj p.1 p.2 ≠ G₀_sig.Adj p.1 p.2).card := by
      refine Finset.card_bij (fun p _ ↦ (α p.1, α p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, G₀_sig,
          SimpleGraph.comap_adj, Equiv.symm_apply_apply] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (α.injective (congrArg Prod.fst h)) (α.injective (congrArg Prod.snd h))
      · intro q hq
        refine ⟨(α.symm q.1, α.symm q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, G₀_sig,
          SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hq ⊢
        exact hq
    have hdeg_bij : ∀ (p : V_sig) (c : Fin m),
        (Finset.univ.filter fun v ↦ G₀_sig.Adj p ⟨c, v⟩).card =
          (Finset.univ.filter fun j : Fin N ↦ ψ j = c ∧ G₀.Adj (α.symm p) j).card := by
      intro p c
      refine Finset.card_bij (fun v _ ↦ α.symm ⟨c, v⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G₀_sig,
          SimpleGraph.comap_adj] at hv ⊢
        exact ⟨congrArg Sigma.fst (α.apply_symm_apply ⟨c, v⟩), hv⟩
      · intro v₁ _ v₂ _ h
        have h' : (⟨c, v₁⟩ : V_sig) = ⟨c, v₂⟩ := by
          simpa only [Equiv.apply_symm_apply] using congrArg α h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_fst : (α j).1 = c := hj.1
        rcases hα : α j with ⟨x, w⟩
        have hx : x = c := by simpa [hα] using hj_fst
        subst hx
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G₀_sig, SimpleGraph.comap_adj]
          rw [← hα, α.symm_apply_apply]
          exact hj.2
        · rw [← hα, α.symm_apply_apply]
    have hcast : (((Finset.univ.filter fun p : Fin N × Fin N ↦
          G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card : ℝ)) ≤
        5 * ∑ p : V_sig, ∑ c : Fin m,
          |((Finset.univ.filter fun v ↦ G₀_sig.Adj p ⟨c, v⟩).card : ℝ) - (D p.1 c : ℝ)| := by
      rw [hham_eq]
      have hnat : ((Finset.univ.filter fun p : V_sig × V_sig ↦
            G_sig.Adj p.1 p.2 ≠ G₀_sig.Adj p.1 p.2).card : ℝ) ≤
          ((5 * ∑ a : Fin m, ∑ u, ∑ c : Fin m,
            Int.natAbs (((Finset.univ.filter fun v ↦
              G₀_sig.Adj ⟨a, u⟩ ⟨c, v⟩).card : ℤ) - (D a c : ℤ)) : ℕ) : ℝ) := by
        exact_mod_cast hG_ham_sig
      refine hnat.trans_eq ?_
      push_cast
      congr 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      rfl
    refine hcast.trans_eq ?_
    congr 1
    refine Fintype.sum_equiv α.symm _ _ fun p ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hp : ψ (α.symm p) = p.1 := congrArg Sigma.fst (α.apply_symm_apply p)
    rw [hdeg_bij p c, hp]

private lemma sum_coarseDegCount_sub_le {N r m : ℕ} (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
    (D : Matrix (Fin m) (Fin m) ℕ) {u₀ : Fin N × Fin N → ℝ} {η : ℝ}
    (hdeg₀ : ∀ (i : Fin N) (c : Fin m),
      |coarseDegCount coarse φ b hb i c u₀ - coarseDegMean coarse φ b i c| ≤ η * (N : ℝ)) :
    ∑ i : Fin N, ∑ c : Fin m,
        |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)| ≤
      (N : ℝ) * (m : ℝ) * (η * (N : ℝ) + 1) +
        ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
          ∑ c : Fin m,
            |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * (b s t : ℝ)) -
              (D (coarse s) c : ℝ)| := by
  classical
  set idealDeg : Fin r → Fin m → ℝ := fun s c ↦
    ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
      ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * (b s t : ℝ)
  have hideal_eq : ∀ (i : Fin N) (c : Fin m),
      idealDeg (φ i) c = ∑ j : Fin N, if coarse (φ j) = c then (b (φ i) (φ j) : ℝ) else 0 := by
    intro i c
    simp only [idealDeg, ← Finset.sum_filter]
    have hpart : (Finset.univ.filter fun j : Fin N ↦ coarse (φ j) = c) =
        (Finset.univ.filter fun t : Fin r ↦ coarse t = c).biUnion
          (fun t ↦ Finset.univ.filter fun j : Fin N ↦ φ j = t) := by
      ext j; simp
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ φ j = t), (b (φ i) (φ j) : ℝ) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ φ j = t), (b (φ i) t : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  have hmean_ideal : ∀ (i : Fin N) (c : Fin m),
      |coarseDegMean coarse φ b i c - idealDeg (φ i) c| ≤ 1 := by
    intro i c
    have hdiff : coarseDegMean coarse φ b i c - idealDeg (φ i) c =
        -(if coarse (φ i) = c then (b (φ i) (φ i) : ℝ) else 0) := by
      rw [hideal_eq, coarseDegMean, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        have hij : i ≠ j := hj.symm
        by_cases hcj : coarse (φ j) = c <;> simp [hcj, hij])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      by_cases hci : coarse (φ i) = c <;> simp [hci]
    rw [hdiff, abs_neg]
    split_ifs
    · rw [abs_of_nonneg (b (φ i) (φ i)).property.1]
      exact (b (φ i) (φ i)).property.2
    · simp
  have hpt_err : ∀ (i : Fin N) (c : Fin m),
      |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)| ≤
        (η * (N : ℝ) + 1) + |idealDeg (φ i) c - (D (coarse (φ i)) c : ℝ)| := fun i c ↦ by
    have htri₁ := abs_sub_le (coarseDegCount coarse φ b hb i c u₀)
      (coarseDegMean coarse φ b i c) (D (coarse (φ i)) c : ℝ)
    have htri₂ := abs_sub_le (coarseDegMean coarse φ b i c)
      (idealDeg (φ i) c) (D (coarse (φ i)) c : ℝ)
    linarith [hdeg₀ i c, hmean_ideal i c]
  have hgroup_fine : ∑ i : Fin N, ∑ c : Fin m, |idealDeg (φ i) c - (D (coarse (φ i)) c : ℝ)| =
      ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
        ∑ c : Fin m, |idealDeg s c - (D (coarse s) c : ℝ)| := by
    have huniv : (Finset.univ : Finset (Fin N)) =
        Finset.univ.biUnion (fun s : Fin r ↦ Finset.univ.filter fun i : Fin N ↦ φ i = s) := by
      ext i; simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ φ i = s),
            ∑ c : Fin m, |idealDeg (φ i) c - (D (coarse (φ i)) c : ℝ)| =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ φ i = s),
            ∑ c : Fin m, |idealDeg s c - (D (coarse s) c : ℝ)| :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  calc
    ∑ i : Fin N, ∑ c : Fin m,
        |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)|
        ≤ ∑ i : Fin N, ∑ c : Fin m,
            ((η * (N : ℝ) + 1) + |idealDeg (φ i) c - (D (coarse (φ i)) c : ℝ)|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hpt_err i c
    _ = (∑ _i : Fin N, ∑ _c : Fin m, (η * (N : ℝ) + 1)) +
          ∑ i : Fin N, ∑ c : Fin m, |idealDeg (φ i) c - (D (coarse (φ i)) c : ℝ)| := by
          simp_rw [Finset.sum_add_distrib]
    _ = (N : ℝ) * (m : ℝ) * (η * (N : ℝ) + 1) +
          ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
            ∑ c : Fin m, |idealDeg s c - (D (coarse s) c : ℝ)| := by
          rw [hgroup_fine]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Coarse-equitable probabilistic rounding of a fine matrix pullback**: for every coarse part
count `m` and tolerance `δ > 0`, there exists a vertex threshold `N₀` (depending **only** on `m`
and `δ`) such that for every `N ≥ N₀`, every fine partition size `r`, coarse-refinement map
`coarse : Fin r → Fin m`, vertex assignment `φ : Fin N → Fin r`, symmetric `[0, 1]` matrix `b` on
`Fin r`, and admissible integer coarse degree matrix `D`, there exists a simple graph `G` on
`Fin N` for which `i ↦ coarse (φ i)` is an equitable partition with quotient `D` and whose cut
distance to `(Graphon.ofMatrix _ b hb).comap φ` is at most `δ` plus five times the normalized
coarse degree-rounding error. -/
theorem exists_equitable_graph_cutDist_comap_ofMatrix_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
      ∀ {r : ℕ} [NeZero r] (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
        (b : Fin r → Fin r → Set.Icc (0 : ℝ) 1) (hb : ∀ s t, b s t = b t s)
        (D : Matrix (Fin m) (Fin m) ℕ),
        (∀ a : Fin m,
          Even ((Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card * D a a) ∧
            D a a < (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card) →
        (∀ a c : Fin m, a ≠ c →
          D a c ≤ (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = c).card) →
        (∀ a c : Fin m,
          (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card * D a c =
            (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = c).card * D c a) →
        ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          Matrix.IsEquitablePartition (fun i : Fin N ↦ coarse (φ i))
            (fun a c ↦ (D a c : ℝ)) (G.adjMatrix ℝ) ∧
          cutDist (finiteGraphGraphon G)
              ((Graphon.ofMatrix (uniformOn Set.univ) b hb).comap
                φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N)))) ≤
            δ + (5 / ((N : ℝ) ^ 2)) *
              ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
                ∑ c : Fin m,
                  |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                      ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * (b s t : ℝ)) -
                    (D (coarse s) c : ℝ)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun {N} _ _ {r} _ coarse _ _ _ _ _ _ _ ↦ ?_⟩
    exact Fin.elim0 (coarse ⟨0, NeZero.pos r⟩)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set η : ℝ := δ / (20 * (m : ℝ))
  have hη : 0 < η := by positivity
  have ht₁ := (tendsto_two_mul_four_pow_mul_exp (half_pos hδ)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ht₂ := (tendsto_coarseDeg_union_tail m hη).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ht₃ : ∀ᶠ N : ℕ in atTop, 1 ≤ (δ / 2) * (N : ℝ) ∧ (20 * (m : ℝ)) / δ ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈max (2 / δ) ((20 * (m : ℝ)) / δ)⌉₊] with N hN
    have hNR : max (2 / δ) ((20 * (m : ℝ)) / δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h₁ : 2 / δ ≤ (N : ℝ) := (le_max_left _ _).trans hNR
    have h₂ : (20 * (m : ℝ)) / δ ≤ (N : ℝ) := (le_max_right _ _).trans hNR
    rw [div_le_iff₀ hδ] at h₁
    exact ⟨by linarith, h₂⟩
  obtain ⟨N₀, hN₀⟩ := (ht₁.and (ht₂.and ht₃)).exists_forall_of_atTop
  refine ⟨N₀, fun {N} _ hN {r} _ coarse φ b hb D hdiag hoff hsym ↦ ?_⟩
  classical
  obtain ⟨hbound₁, hbound₂, hδN, hdiag_err⟩ := hN₀ N hN
  set W_disc := (Graphon.ofMatrix (uniformOn Set.univ) b hb).comap
    φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N)))
  set E₁ : Set (Fin N × Fin N → ℝ) :=
    {u | δ / 2 ≤ cutDist (finiteGraphGraphon (coinGraph φ b hb u)) W_disc}
  set E₂ : Set (Fin N × Fin N → ℝ) :=
    ⋃ ic : Fin N × Fin m,
      {u | η * (N : ℝ) ≤
        |coarseDegCount coarse φ b hb ic.1 ic.2 u - coarseDegMean coarse φ b ic.1 ic.2|}
  have hE₁ : (coinLaw N).real E₁ < 1 / 2 :=
    (coinLaw_cutDist_tail φ b hb hδN).trans_lt hbound₁
  have hE₂ : (coinLaw N).real E₂ < 1 / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    refine (Finset.sum_le_sum fun ic _ ↦
      coinLaw_coarseDeg_tail coarse φ b hb ic.1 ic.2 hη.le).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    convert hbound₂ using 1
    push_cast
    ring
  have hex_u : ∃ u₀ : Fin N × Fin N → ℝ, u₀ ∉ E₁ ∧ u₀ ∉ E₂ := by
    by_contra! hbad
    have hcover : (Set.univ : Set (Fin N × Fin N → ℝ)) ⊆ E₁ ∪ E₂ := fun u _ ↦ by
      by_cases hu : u ∈ E₁
      · exact Or.inl hu
      · exact Or.inr (hbad u hu)
    have hone : (1 : ℝ) < 1 := by
      calc
        (1 : ℝ) = (coinLaw N).real Set.univ := probReal_univ.symm
        _ ≤ (coinLaw N).real (E₁ ∪ E₂) := measureReal_mono hcover
        _ ≤ (coinLaw N).real E₁ + (coinLaw N).real E₂ := measureReal_union_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hE₁ hE₂
        _ = 1 := by norm_num
    exact lt_irrefl 1 hone
  obtain ⟨u₀, hu₁, hu₂⟩ := hex_u
  have hcut₀ : cutDist (finiteGraphGraphon (coinGraph φ b hb u₀)) W_disc ≤ δ / 2 :=
    le_of_not_ge hu₁
  have hdeg₀ : ∀ (i : Fin N) (c : Fin m),
      |coarseDegCount coarse φ b hb i c u₀ - coarseDegMean coarse φ b i c| ≤ η * (N : ℝ) :=
    fun i c ↦ le_of_not_ge fun h ↦ hu₂ (Set.mem_iUnion.mpr ⟨(i, c), h⟩)
  set G₀ : SimpleGraph (Fin N) := coinGraph φ b hb u₀
  obtain ⟨G, hdec, hG_eq, hG_ham⟩ :=
    exists_equitable_fin_of_block_sizes_le (fun i ↦ coarse (φ i)) D hdiag hoff hsym G₀
  refine ⟨G, hdec, hG_eq, ?_⟩
  have hsum_err : (((Finset.univ.filter fun p : Fin N × Fin N ↦
        G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card : ℝ)) ≤
      5 * ∑ i : Fin N, ∑ c : Fin m,
        |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)| := by
    refine hG_ham.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [coarseDegCount, G₀, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hsum_le := sum_coarseDegCount_sub_le coarse φ b hb D hdeg₀
  have hslack : (5 / ((N : ℝ) ^ 2)) * ((N : ℝ) * (m : ℝ) * (η * (N : ℝ) + 1)) ≤ δ / 2 := by
    have h1 : (5 / ((N : ℝ) ^ 2)) * ((N : ℝ) * (m : ℝ) * (η * (N : ℝ) + 1)) =
        5 * (m : ℝ) * η + (5 * (m : ℝ)) / (N : ℝ) := by field_simp
    have h2 : 5 * (m : ℝ) * η = δ / 4 := by
      simp only [η]
      have hm_ne : (m : ℝ) ≠ 0 := hmR.ne'
      field_simp
      ring
    have h3 : (5 * (m : ℝ)) / (N : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ hNpos]
      rw [div_le_iff₀ hδ] at hdiag_err
      linarith
    linarith
  have hcut_G_G₀ : cutDist (finiteGraphGraphon G) (finiteGraphGraphon G₀) ≤
      δ / 2 + (5 / ((N : ℝ) ^ 2)) *
        ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
          ∑ c : Fin m,
            |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * (b s t : ℝ)) -
              (D (coarse s) c : ℝ)| := by
    refine (cutDist_finiteGraphGraphon_le_hamming G G₀).trans
      ((div_le_div_of_nonneg_right hsum_err hNsq.le).trans ?_)
    calc
      (5 * ∑ i : Fin N, ∑ c : Fin m,
          |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)|) / ((N : ℝ) ^ 2)
          = (5 / ((N : ℝ) ^ 2)) * ∑ i : Fin N, ∑ c : Fin m,
              |coarseDegCount coarse φ b hb i c u₀ - (D (coarse (φ i)) c : ℝ)| := by ring
      _ ≤ (5 / ((N : ℝ) ^ 2)) * ((N : ℝ) * (m : ℝ) * (η * (N : ℝ) + 1) +
            ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
              ∑ c : Fin m,
                |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                    ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * (b s t : ℝ)) -
                  (D (coarse s) c : ℝ)|) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ _ := by linarith
  calc
    cutDist (finiteGraphGraphon G) W_disc
        ≤ cutDist (finiteGraphGraphon G) (finiteGraphGraphon G₀) +
            cutDist (finiteGraphGraphon G₀) W_disc := cutDist_triangle _ _ _
    _ ≤ _ := by linarith [hcut_G_G₀, hcut₀]

/-- **Coarse-equitable probabilistic rounding of a `stepGraphon`**: combining
`exists_equitable_graph_cutDist_comap_ofMatrix_le` with `cutDist_comap_ofMatrix_stepGraphon_le`
via the cut-distance triangle inequality produces a finite simple graph `G` on `Fin N` (`N ≥ N₀`,
where `N₀` depends only on `m` and `δ`) with an exact coarse equitable partition and an explicit
cut-distance bound to `stepGraphon P hP val hsymm`. -/
theorem exists_equitable_graph_cutDist_stepGraphon_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {N : ℕ} [NeZero N], N₀ ≤ N →
      ∀ {r : ℕ} [NeZero r] (P : Finpartition (Set.univ : Set Ω))
        (hP : ∀ p ∈ P.parts, MeasurableSet p) (e : P.parts ≃ Fin r)
        (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ p q, val p q = val q p)
        (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
        (D : Matrix (Fin m) (Fin m) ℕ),
        (∀ a : Fin m,
          Even ((Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card * D a a) ∧
            D a a < (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card) →
        (∀ a c : Fin m, a ≠ c →
          D a c ≤ (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = c).card) →
        (∀ a c : Fin m,
          (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = a).card * D a c =
            (Finset.univ.filter fun i : Fin N ↦ coarse (φ i) = c).card * D c a) →
        ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          Matrix.IsEquitablePartition (fun i : Fin N ↦ coarse (φ i))
            (fun a c ↦ (D a c : ℝ)) (G.adjMatrix ℝ) ∧
          cutDist (finiteGraphGraphon G) (stepGraphon (μ := μ) P hP val hsymm) ≤
            δ +
              (∑ s : Fin r,
                |(((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) / (N : ℝ)) -
                  μ.real ((e.symm s : P.parts) : Set Ω)|) +
              (5 / ((N : ℝ) ^ 2)) *
                ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
                  ∑ c : Fin m,
                    |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                        ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) *
                          (val (e.symm s) (e.symm t) : ℝ)) -
                      (D (coarse s) c : ℝ)| := by
  obtain ⟨N₀, hN₀⟩ := exists_equitable_graph_cutDist_comap_ofMatrix_le m hδ
  refine ⟨N₀, fun {Ω} _ μ _ {N} _ hN {r} _ P hP e val hsymm coarse φ D hdiag hoff hsym ↦ ?_⟩
  obtain ⟨G, hdec, heq, hcut₁⟩ := hN₀ hN coarse φ
    (fun s t ↦ val (e.symm s) (e.symm t)) (fun s t ↦ hsymm (e.symm s) (e.symm t))
    D hdiag hoff hsym
  have hcut₂ := cutDist_comap_ofMatrix_stepGraphon_le (μ := μ) P hP e val hsymm φ
  refine ⟨G, hdec, heq, ?_⟩
  calc
    cutDist (finiteGraphGraphon G) (stepGraphon (μ := μ) P hP val hsymm)
        ≤ cutDist (finiteGraphGraphon G)
            ((Graphon.ofMatrix (uniformOn Set.univ)
              (fun s t ↦ val (e.symm s) (e.symm t))
              (fun s t ↦ hsymm (e.symm s) (e.symm t))).comap
                φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N)))) +
          cutDist
            ((Graphon.ofMatrix (uniformOn Set.univ)
              (fun s t ↦ val (e.symm s) (e.symm t))
              (fun s t ↦ hsymm (e.symm s) (e.symm t))).comap
                φ (measurable_of_finite φ) (uniformOn (Set.univ : Set (Fin N))))
            (stepGraphon (μ := μ) P hP val hsymm) := cutDist_triangle _ _ _
    _ ≤ _ := by linarith [hcut₁, hcut₂]

end EquitableRounding

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Constant-matrix witness**: on `Fin 2`, the Dirac measure at `0` and the uniform measure are
distinct probability measures with $\ell_1$ distance `1`, yet their matrix graphons for the
constant `1 / 2` matrix have cut distance `0`. -/
theorem cutDist_ofMatrix_const_half_eq_zero :
    (Measure.dirac (0 : Fin 2) ≠ uniformOn (Set.univ : Set (Fin 2))) ∧
      cutDist
        (Graphon.ofMatrix (Measure.dirac (0 : Fin 2))
          (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl))
        (Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 2)))
          (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl)) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun ν : Measure (Fin 2) ↦ ν.real {(0 : Fin 2)}) h
    simp [measureReal_def, uniformOn_univ] at h0
  · have hc₁ : Graphon.ofMatrix (Measure.dirac (0 : Fin 2))
        (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl) =
        Graphon.const (Measure.dirac (0 : Fin 2)) ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext i j; simp
    have hc₂ : Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 2)))
        (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl) =
        Graphon.const (uniformOn (Set.univ : Set (Fin 2)))
          ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext i j; simp
    rw [hc₁, hc₂, cutDist_const_const]
    norm_num

/-- **Non-constant corner-matrix witness**: for the symmetric `[1, 0; 0, 0]` matrix on `Fin 2`,
comparing `Measure.dirac 0` and `uniformOn Set.univ` yields exact cut distance `3 / 4` against the
$\ell_1$ upper bound `1` from `cutDist_ofMatrix_le_sum_abs_measureReal_sub`. -/
theorem cutDist_ofMatrix_corner_eq :
    cutDist
        (Graphon.ofMatrix (Measure.dirac (0 : Fin 2))
          (fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0) (fun _ _ ↦ by simp only [and_comm]))
        (Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 2)))
          (fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0) (fun _ _ ↦ by simp only [and_comm])) =
      3 / 4 ∧
      (∑ s : Fin 2,
        |(Measure.dirac (0 : Fin 2)).real {s} -
          (uniformOn (Set.univ : Set (Fin 2))).real {s}|) = 1 := by
  set corner : Fin 2 → Fin 2 → Set.Icc (0 : ℝ) 1 := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hsymm : ∀ s t : Fin 2, corner s t = corner t s := fun _ _ ↦ by simp only [corner, and_comm]
  refine ⟨?_, ?_⟩
  · rw [cutDist_dirac_left]
    set W₂ := Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 2))) corner hsymm
    set K := (Graphon.const (uniformOn (Set.univ : Set (Fin 2)))
      ⟨(Graphon.ofMatrix (Measure.dirac (0 : Fin 2)) corner hsymm) 0 0,
        (Graphon.ofMatrix (Measure.dirac (0 : Fin 2)) corner hsymm).mem_Icc 0 0⟩).toSymmKernel -
      W₂.toSymmKernel
    have hK : ∀ i j : Fin 2, K i j = if i = 0 ∧ j = 0 then 0 else 1 := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [K, W₂, corner]
    have hrect : ∀ S T : Finset (Fin 2),
        K.rectIntegral (uniformOn Set.univ) S T =
          (∑ i ∈ S, ∑ j ∈ T, if i = 0 ∧ j = 0 then (0 : ℝ) else 1) / 4 := by
      intro S T
      rw [SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
      simp_rw [hK]
      norm_num
    refine le_antisymm (cutNorm_le _ fun S _ T _ ↦ ?_) ?_
    · rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset, hrect, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hnonneg : 0 ≤ ∑ i ∈ S.toFinite.toFinset, ∑ j ∈ T.toFinite.toFinset,
          if i = 0 ∧ j = 0 then (0 : ℝ) else 1 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      rw [abs_of_nonneg hnonneg]
      have hle_univ : (∑ i ∈ S.toFinite.toFinset, ∑ j ∈ T.toFinite.toFinset,
            if i = 0 ∧ j = 0 then (0 : ℝ) else 1) ≤
          ∑ i : Fin 2, ∑ j : Fin 2, if i = 0 ∧ j = 0 then (0 : ℝ) else 1 := by
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ by split_ifs <;> norm_num).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have huniv_val : (∑ i : Fin 2, ∑ j : Fin 2, if i = 0 ∧ j = 0 then (0 : ℝ) else 1) = 3 := by
        simp [Fin.sum_univ_two]; norm_num
      linarith
    · have h := abs_rectIntegral_le_cutNorm _ K
        ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
        ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
      rw [hrect] at h
      have huniv_val : (∑ i : Fin 2, ∑ j : Fin 2, if i = 0 ∧ j = 0 then (0 : ℝ) else 1) = 3 := by
        simp [Fin.sum_univ_two]; norm_num
      rw [huniv_val] at h
      norm_num at h
      exact h
  · simp [Fin.sum_univ_two, measureReal_def, uniformOn_univ]
    norm_num

/-- **Equitable rounding witness**: instantiating `exists_equitable_graph_cutDist_comap_ofMatrix_le`
at `m = 1`, `δ = 1 / 2`, and the constant `1 / 2` matrix produces a concrete `(N / 2)`-regular
simple graph on `N ≥ 4` vertices within cut distance `1 / 2` of the constant `1 / 2` graphon on
the unit interval. -/
theorem exists_equitable_graph_cutDist_const_half :
    ∃ (N : ℕ) (_ : NeZero N) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      4 ≤ N ∧ (∀ v : Fin N, G.degree v = N / 2) ∧
        cutDist (finiteGraphGraphon G)
          (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩) ≤ 1 / 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_equitable_graph_cutDist_comap_ofMatrix_le 1 (δ := 1 / 2)
    (by norm_num)
  set N : ℕ := 2 * N₀ + 4
  have hN_ne : NeZero N := ⟨by omega⟩
  set d : ℕ := N₀ + 2
  set D : Matrix (Fin 1) (Fin 1) ℕ := fun _ _ ↦ d
  have hcard : ∀ a : Fin 1,
      (Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = a).card = N := by
    intro a
    rw [Fin.eq_zero a]
    simp
  have hdiag : ∀ a : Fin 1,
      Even ((Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = a).card * D a a) ∧
        D a a < (Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = a).card := by
    intro a
    rw [hcard a]
    refine ⟨⟨(N₀ + 2) * d, by simp only [N, D]; ring⟩, by simp only [N, D, d]; omega⟩
  have hoff : ∀ a c : Fin 1, a ≠ c →
      D a c ≤ (Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = c).card := by
    intro a c hac
    exact absurd (Subsingleton.elim a c) hac
  have hsym : ∀ a c : Fin 1,
      (Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = a).card * D a c =
        (Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = c).card * D c a := by
    intro a c
    rw [Subsingleton.elim a c]
  obtain ⟨G, hdec, heq, hcut⟩ := @hN₀ N hN_ne (by omega) 1 inferInstance (fun s ↦ s)
    (fun _ ↦ 0) (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl) D hdiag hoff hsym
  refine ⟨N, hN_ne, G, hdec, by omega, ?_, ?_⟩
  · intro v
    have hrow := heq v 0
    have huniv : Finset.univ.filter (fun _ : Fin N ↦ (0 : Fin 1) = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ rfl
    rw [huniv] at hrow
    have hsum : ∑ w : Fin N, G.adjMatrix ℝ v w = (G.degree v : ℝ) := by
      simp only [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      congr 1
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [G.mem_neighborFinset]
    rw [hsum] at hrow
    dsimp only [D] at hrow
    have hd_eq : G.degree v = d := by exact_mod_cast hrow
    have hdiv : N / 2 = d := by omega
    rw [hd_eq, hdiv]
  · have hconst : (Graphon.ofMatrix (uniformOn (Set.univ : Set (Fin 1)))
        (fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) (fun _ _ ↦ rfl)).comap
          (fun _ : Fin N ↦ (0 : Fin 1)) (measurable_of_finite _)
          (uniformOn (Set.univ : Set (Fin N))) =
        Graphon.const (uniformOn (Set.univ : Set (Fin N))) ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext i j
      simp
    rw [hconst, cutDist_const_right] at hcut
    rw [cutDist_const_right]
    refine hcut.trans_eq ?_
    have herr : ((N : ℝ) * (1 / 2 : ℝ) - (d : ℝ)) = 0 := by
      simp only [N, d]
      push_cast
      ring
    have hsum_zero :
        (∑ s : Fin 1, ((Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = s).card : ℝ) *
          ∑ c : Fin 1,
            |(∑ t ∈ Finset.univ.filter (fun t : Fin 1 ↦ t = c),
                ((Finset.univ.filter fun _ : Fin N ↦ (0 : Fin 1) = t).card : ℝ) * (1 / 2 : ℝ)) -
              (D s c : ℝ)|) = 0 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hf1 : Finset.univ.filter (fun t : Fin 1 ↦ t = 0) = {0} := by
        ext t
        simp [Fin.eq_zero t]
      rw [hf1, Finset.sum_singleton, hcard 0]
      dsimp only [D]
      rw [herr, abs_zero, mul_zero]
    rw [hsum_zero, mul_zero, add_zero]

end Witnesses

end DenseGraphLimits
