/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Rao's Uniform Weak-Convergence Theorem on Equicontinuous Families

This module establishes **Rao's theorem** (R. R. Rao, *Relations between weak and uniform
convergence of measures with applications*, Ann. Math. Statist. 33 (1962), Theorem 3.2; see also
Bogachev, *Weak Convergence of Measures*, Theorem 2.2.8): if a sequence (or filter) of Borel
probability measures `μs` converges weakly to `μ` and forms a tight family together with `μ` (which
is automatic for weakly convergent sequences on any Polish space), then integrals converge
**uniformly** across any uniformly bounded pointwise equicontinuous family `f : ι → E → ℝ`.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous_of_isTight`:
  filter-general uniform weak convergence under an explicit tightness hypothesis on normal `T2`
  spaces.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous`:
  Rao's theorem for weakly convergent sequences of probability measures on a Polish Borel space.
* `MeasureTheory.ProbabilityMeasure.tendsto_iSup_abs_integral_sub_of_equicontinuous`:
  supremum formulation `⨆ i, |∫ f i dμₙ - ∫ f i dμ| → 0`.
* `MeasureTheory.exists_not_uniform_integral_of_not_equicontinuous` and
  `MeasureTheory.exists_not_uniform_integral_of_not_bounded`:
  counterexamples showing neither equicontinuity nor uniform boundedness can be omitted.

## References

* Christoph Kühn, Christopher Lorenz, *Insider trading in discrete time Kyle games*,
  arXiv:2312.00904 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology Uniformity

namespace MeasureTheory

section RaoEquicontinuous

private lemma integrable_of_continuous_of_abs_le
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : ProbabilityMeasure E) {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    Integrable g (ν : Measure E) :=
  Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hb x)

/-- **Rao's uniform weak-convergence theorem (tight filter version)**: if `μs` converges weakly
to `μ` along a filter `l` on a normal `T2` space `E` with `OpensMeasurableSpace E`, and `{μ} ∪
range μs` is tight, then `∫ f i d(μs k)` converges to `∫ f i dμ` uniformly in `i : ι` over any
uniformly bounded pointwise equicontinuous family `f : ι → E → ℝ`. -/
theorem ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous_of_isTight
    {E ι κ : Type*} [TopologicalSpace E] [T2Space E] [NormalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter κ} {μs : κ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμ : Tendsto μs l (𝓝 μ))
    (htight : IsTightMeasureSet (insert (μ : Measure E) (Set.range fun k ↦ (μs k : Measure E))))
    (f : ι → E → ℝ) {M : ℝ} (hbdd : ∀ i x, |f i x| ≤ M) (hequi : Equicontinuous f) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l,
      ∀ i : ι, |∫ x, f i x ∂(μs k : Measure E) - ∫ x, f i x ∂(μ : Measure E)| < ε := by
  classical
  intro ε hε
  by_cases hι : IsEmpty ι
  · filter_upwards with k i
    exact hι.elim i
  have hι_ne : Nonempty ι := not_isEmpty_iff.1 hι
  let M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hbdd' : ∀ i x, |f i x| ≤ M' := fun i x ↦ (hbdd i x).trans (le_max_left M 1)
  let η : ℝ := ε / 9
  have hη : 0 < η := by positivity
  let δ : ℝ≥0∞ := ENNReal.ofReal (η / M')
  have hδpos : 0 < δ := ENNReal.ofReal_pos.2 (div_pos hη hM'pos)
  obtain ⟨K, hK_comp, hK_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight δ hδpos
  have hK_real (ν : ProbabilityMeasure E)
      (hν : (ν : Measure E) ∈ insert (μ : Measure E) (Set.range fun k ↦ (μs k : Measure E))) :
      (ν : Measure E).real Kᶜ ≤ η / M' := by
    have h1 := hK_le (ν : Measure E) hν
    have h2 : ((ν : Measure E) Kᶜ).toReal ≤ δ.toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (div_nonneg hη.le hM'pos.le)] at h2
  have hU_exist : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ i : ι, |f i y - f i x| < η := by
    intro x
    have hx := (hequi x) {p : ℝ × ℝ | dist p.1 p.2 < η} (Metric.dist_mem_uniformity hη)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.1 hx
    exact ⟨U, hUopen, hxU, fun y hy i ↦ by
      have h' : dist (f i x) (f i y) < η := hUsub hy i
      rwa [Real.dist_eq, abs_sub_comm] at h'⟩
  choose U hU_open hU_mem hU_bd using hU_exist
  obtain ⟨t₀, ht₀_sub, -, ht₀_cov⟩ :=
    hK_comp.elim_finite_subcover_image (fun x _ ↦ hU_open x)
      (fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, hU_mem x⟩)
  let V : Set E := ⋃ x ∈ t₀, U x
  have hV_open : IsOpen V := isOpen_biUnion fun x _ ↦ hU_open x
  have hKV : K ⊆ V := ht₀_cov
  have hpt_tb : ∀ x ∈ K, TotallyBounded (Set.range fun i ↦ f i x) := fun x _ ↦ by
    refine (isCompact_Icc (a := -M') (b := M')).totallyBounded.subset ?_
    rintro _ ⟨i, rfl⟩
    exact abs_le.1 (hbdd' i x)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    (hequi.equicontinuousOn K).exists_finite_approx_of_isCompact hK_comp hpt_tb
      (Metric.dist_mem_uniformity hη)
  have hV_close : ∀ i : ι, ∃ j ∈ t, ∀ y ∈ V, |f i y - f j y| < 3 * η := by
    intro i
    obtain ⟨j, hj, hij⟩ := ht_cov i
    refine ⟨j, hj, fun y hy ↦ ?_⟩
    rcases mem_iUnion₂.1 hy with ⟨x, hx, hyx⟩
    have h1 : |f i y - f i x| < η := hU_bd x y hyx i
    have h2 : |f i x - f j x| < η := by
      have h' : dist (f i x) (f j x) < η := hij x (ht₀_sub hx)
      rwa [Real.dist_eq] at h'
    have h3 : |f j x - f j y| < η := by
      simpa only [abs_sub_comm] using hU_bd x y hyx j
    calc
      |f i y - f j y| = |(f i y - f i x) + (f i x - f j x) + (f j x - f j y)| := by ring_nf
      _ ≤ |f i y - f i x| + |f i x - f j x| + |f j x - f j y| := abs_add_three _ _ _
      _ < η + η + η := add_lt_add (add_lt_add h1 h2) h3
      _ = 3 * η := by ring
  obtain ⟨χ, hχV, hχK, hχIcc⟩ := exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl
    hK_comp.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  let g : ι → E →ᵇ ℝ := fun j ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ χ x * f j x) (χ.continuous.mul (hequi.continuous j)) M' fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h01 := hχIcc x
      have hχabs : |χ x| ≤ 1 := abs_le.2 ⟨by linarith [h01.1], h01.2⟩
      exact (mul_le_mul hχabs (hbdd' j x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M')
  have hg_tendsto : ∀ᶠ k in l, ∀ j ∈ t,
      |∫ x, g j x ∂(μs k : Measure E) - ∫ x, g j x ∂(μ : Measure E)| < η := by
    refine ht_fin.eventually_all.2 fun j _ ↦ ?_
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) (g j)
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hlim) η hη
  have h_approx (ν : ProbabilityMeasure E)
      (hνK : (ν : Measure E).real Kᶜ ≤ η / M') (i j : ι)
      (hjV : ∀ y ∈ V, |f i y - f j y| < 3 * η) :
      |∫ x, f i x ∂(ν : Measure E) - ∫ x, g j x ∂(ν : Measure E)| ≤ 4 * η := by
    have hfi_int : Integrable (f i) (ν : Measure E) :=
      integrable_of_continuous_of_abs_le ν (hequi.continuous i) (hbdd' i)
    have hgj_int : Integrable (g j) (ν : Measure E) :=
      (g j).integrable (ν : Measure E)
    have h_ind_int : Integrable (fun x : E ↦ 3 * η + M' * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x)
        (ν : Measure E) :=
      (integrable_const (3 * η)).add
        ((integrable_indicator_iff hK_comp.isClosed.measurableSet.compl).2
          (integrable_const (1 : ℝ)).integrableOn |>.const_mul M')
    have h_pw : ∀ x : E, |f i x - g j x| ≤ 3 * η + M' * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      change |f i x - χ x * f j x| ≤ _
      have hχ0 : 0 ≤ χ x := (hχIcc x).1
      have hχ1 : χ x ≤ 1 := (hχIcc x).2
      by_cases hxK : x ∈ K
      · have hxV : x ∈ V := hKV hxK
        have hχx : χ x = 1 := hχK hxK
        rw [hχx, one_mul, Set.indicator_of_notMem (by simp [hxK]), mul_zero, add_zero]
        exact (hjV x hxV).le
      · rw [Set.indicator_of_mem (by simpa using hxK), mul_one]
        by_cases hxV : x ∈ V
        · have h_decomp : f i x - χ x * f j x = χ x * (f i x - f j x) + (1 - χ x) * f i x := by
            ring
          calc
            |f i x - χ x * f j x| ≤ |χ x * (f i x - f j x)| + |(1 - χ x) * f i x| := by
              rw [h_decomp]; exact abs_add_le _ _
            _ = χ x * |f i x - f j x| + (1 - χ x) * |f i x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_nonneg (sub_nonneg.2 hχ1)]
            _ ≤ 1 * (3 * η) + 1 * M' := by
              gcongr
              · exact (hjV x hxV).le
              · linarith
              · exact hbdd' i x
            _ = 3 * η + M' := by ring
        · have hχx : χ x = 0 := hχV hxV
          rw [hχx, zero_mul, sub_zero]
          exact (hbdd' i x).trans (le_add_of_nonneg_left (by positivity))
    calc
      |∫ x, f i x ∂(ν : Measure E) - ∫ x, g j x ∂(ν : Measure E)|
          = ‖∫ x, (f i x - g j x) ∂(ν : Measure E)‖ := by
            rw [integral_sub hfi_int hgj_int, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖f i x - g j x‖ ∂(ν : Measure E) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (3 * η + M' * Kᶜ.indicator (fun _ ↦ (1 : ℝ)) x) ∂(ν : Measure E) := by
            refine integral_mono (hfi_int.sub hgj_int).norm h_ind_int fun x ↦ ?_
            simpa only [Real.norm_eq_abs] using h_pw x
      _ = 3 * η + M' * (ν : Measure E).real Kᶜ := by
            rw [integral_add (integrable_const _)
              (((integrable_indicator_iff hK_comp.isClosed.measurableSet.compl).2
                (integrable_const (1 : ℝ)).integrableOn).const_mul M'),
              integral_const, smul_eq_mul, integral_const_mul,
              integral_indicator hK_comp.isClosed.measurableSet.compl,
              setIntegral_const, smul_eq_mul, mul_one]
            simp [Measure.real]
      _ ≤ 3 * η + M' * (η / M') := by gcongr
      _ = 4 * η := by field_simp [hM'pos.ne']; ring
  filter_upwards [hg_tendsto] with k hk i
  obtain ⟨j, hj, hjV⟩ := hV_close i
  have hk_real : (μs k : Measure E).real Kᶜ ≤ η / M' :=
    hK_real (μs k) (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have hμ_real : (μ : Measure E).real Kᶜ ≤ η / M' :=
    hK_real μ (Set.mem_insert _ _)
  have h1 := h_approx (μs k) hk_real i j hjV
  have h2 := hk j hj
  have h3 := h_approx μ hμ_real i j hjV
  have hsplit : ∫ x, f i x ∂(μs k : Measure E) - ∫ x, f i x ∂(μ : Measure E) =
      (∫ x, f i x ∂(μs k : Measure E) - ∫ x, g j x ∂(μs k : Measure E)) +
      (∫ x, g j x ∂(μs k : Measure E) - ∫ x, g j x ∂(μ : Measure E)) +
      (∫ x, g j x ∂(μ : Measure E) - ∫ x, f i x ∂(μ : Measure E)) := by ring
  calc
    |∫ x, f i x ∂(μs k : Measure E) - ∫ x, f i x ∂(μ : Measure E)|
        ≤ |∫ x, f i x ∂(μs k : Measure E) - ∫ x, g j x ∂(μs k : Measure E)| +
          |∫ x, g j x ∂(μs k : Measure E) - ∫ x, g j x ∂(μ : Measure E)| +
          |∫ x, g j x ∂(μ : Measure E) - ∫ x, f i x ∂(μ : Measure E)| := by
          rw [hsplit]; exact abs_add_three _ _ _
    _ < 4 * η + η + 4 * η := by
          rw [abs_sub_comm (∫ x, g j x ∂(μ : Measure E))]
          linarith
    _ = ε := by dsimp [η]; ring

/-- **Rao's theorem on Polish spaces**: if `μs : ℕ → ProbabilityMeasure E` converges weakly to `μ`
on a Polish Borel space `E`, then `∫ f i d(μs n)` converges to `∫ f i dμ` uniformly over every
uniformly bounded pointwise equicontinuous family `f : ι → E → ℝ`. -/
theorem ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous
    {E ι : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (hμ : Tendsto μs atTop (𝓝 μ))
    (f : ι → E → ℝ) {M : ℝ} (hbdd : ∀ i x, |f i x| ≤ M) (hequi : Equicontinuous f) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ i : ι, |∫ x, f i x ∂(μs n : Measure E) - ∫ x, f i x ∂(μ : Measure E)| < ε := by
  let _ : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  have htight_seq : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)) :=
    TauCeti.isTightMeasureSet_range_of_tendsto hμ
  have htight_sing : IsTightMeasureSet {(μ : Measure E)} := isTightMeasureSet_singleton
  have htight : IsTightMeasureSet (insert (μ : Measure E) (Set.range fun n ↦ (μs n : Measure E))) :=
    by
    simpa only [Set.singleton_union] using htight_sing.union htight_seq
  exact ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous_of_isTight
    hμ htight f hbdd hequi

/-- **Supremum formulation of Rao's theorem**: under the hypotheses of
`tendsto_integral_uniformly_of_equicontinuous`, the uniform error supremum
`⨆ i, |∫ f i d(μs n) - ∫ f i dμ|` tends to `0`. -/
theorem ProbabilityMeasure.tendsto_iSup_abs_integral_sub_of_equicontinuous
    {E ι : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (hμ : Tendsto μs atTop (𝓝 μ))
    (f : ι → E → ℝ) {M : ℝ} (hbdd : ∀ i x, |f i x| ≤ M) (hequi : Equicontinuous f) :
    Tendsto
      (fun n ↦ ⨆ i : ι, |∫ x, f i x ∂(μs n : Measure E) - ∫ x, f i x ∂(μ : Measure E)|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ProbabilityMeasure.tendsto_integral_uniformly_of_equicontinuous hμ f hbdd hequi (ε / 2)
      (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · by_cases hι : IsEmpty ι
    · simpa [iSup_of_empty'] using hε
    · have : Nonempty ι := not_isEmpty_iff.1 hι
      exact (ciSup_le fun i ↦ (hN n hn i).le).trans_lt (half_lt_self hε)
  · by_cases hι : IsEmpty ι
    · simp [iSup_of_empty']
    · have : Nonempty ι := not_isEmpty_iff.1 hι
      exact le_ciSup_of_le ⟨2 * max M 0, by
        rintro _ ⟨i, rfl⟩
        have hi_int (ν : ProbabilityMeasure E) : Integrable (f i) (ν : Measure E) :=
          integrable_of_continuous_of_abs_le ν (hequi.continuous i) fun x ↦
            (hbdd i x).trans (le_max_left M 0)
        have h_bd (ν : ProbabilityMeasure E) : |∫ x, f i x ∂(ν : Measure E)| ≤ max M 0 := by
          calc
            |∫ x, f i x ∂(ν : Measure E)| ≤ ∫ x, |f i x| ∂(ν : Measure E) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (f i) (μ := (ν : Measure E))
            _ ≤ ∫ _ : E, max M 0 ∂(ν : Measure E) :=
              integral_mono (hi_int ν).abs (integrable_const _) fun x ↦
                (hbdd i x).trans (le_max_left M 0)
            _ = max M 0 := by simp
        calc
          |∫ x, f i x ∂(μs n : Measure E) - ∫ x, f i x ∂(μ : Measure E)|
              ≤ |∫ x, f i x ∂(μs n : Measure E)| + |∫ x, f i x ∂(μ : Measure E)| :=
                abs_sub _ _
          _ ≤ max M 0 + max M 0 := add_le_add (h_bd (μs n)) (h_bd μ)
          _ = 2 * max M 0 := by ring⟩
        (Classical.arbitrary ι) (abs_nonneg _)

end RaoEquicontinuous

section Counterexamples

private noncomputable def raoSeqMeasure (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (1 / ((n : ℝ) + 1)), Measure.dirac.isProbabilityMeasure⟩

private noncomputable def raoLimMeasure : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

private lemma tendsto_raoSeqMeasure : Tendsto raoSeqMeasure atTop (𝓝 raoLimMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have h1 : Tendsto (fun n : ℕ ↦ φ (1 / ((n : ℝ) + 1))) atTop (𝓝 (φ 0)) :=
    (φ.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [raoSeqMeasure, raoLimMeasure, ProbabilityMeasure.coe_mk, integral_dirac] using h1

/-- **Counterexample (necessity of equicontinuity)**: on `ℝ`, `δ_{1/(n+1)} → δ_0` weakly, and
the family `f i x = min 1 ((i + 1) * |x|)` is uniformly bounded by `1` with every `f i`
continuous, yet `⨆ i, |∫ f i dμₙ - ∫ f i dμ| = 1` for all `n` (so uniform convergence fails). -/
theorem exists_not_uniform_integral_of_not_equicontinuous :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) (f : ℕ → ℝ → ℝ),
      Tendsto μs atTop (𝓝 μ) ∧ (∀ i x, |f i x| ≤ 1) ∧ (∀ i, Continuous (f i)) ∧
      ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ i : ℕ, |∫ x, f i x ∂(μs n : Measure ℝ) - ∫ x, f i x ∂(μ : Measure ℝ)| < ε := by
  let f : ℕ → ℝ → ℝ := fun i x ↦ min 1 (((i : ℝ) + 1) * |x|)
  refine ⟨raoSeqMeasure, raoLimMeasure, f, tendsto_raoSeqMeasure, ?_, ?_, ?_⟩
  · intro i x
    have hnn : 0 ≤ ((i : ℝ) + 1) * |x| := by positivity
    rw [abs_of_nonneg (le_min zero_le_one hnn)]
    exact min_le_left _ _
  · intro i
    fun_prop
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (1 / 2) (by norm_num))
    have hspec := hN N le_rfl N
    have hval1 : ∫ x, f N x ∂(raoSeqMeasure N : Measure ℝ) = 1 := by
      simp only [raoSeqMeasure, ProbabilityMeasure.coe_mk, integral_dirac, f]
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      rw [abs_of_pos (one_div_pos.2 hpos), mul_one_div_cancel hpos.ne', min_self]
    have hval0 : ∫ x, f N x ∂(raoLimMeasure : Measure ℝ) = 0 := by
      simp [raoLimMeasure, f]
    rw [hval1, hval0] at hspec
    norm_num at hspec

private noncomputable def raoTailCoeff (n : ℕ) : ℝ≥0 := (1 : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma coe_raoTailCoeff (n : ℕ) :
    ((raoTailCoeff n : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by
  simp [raoTailCoeff]

private noncomputable def raoHeavyTailMeasure (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(((1 : ℝ≥0) - raoTailCoeff n : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    ((raoTailCoeff n : ℝ≥0) : ℝ≥0∞) • Measure.dirac ((n : ℝ) + 1), by
    refine ⟨?_⟩
    have hn : raoTailCoeff n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, mul_one, ← ENNReal.coe_add, tsub_add_cancel_of_le hn, ENNReal.coe_one]⟩

/-- **Counterexample (necessity of uniform boundedness)**: on `ℝ`, the mixtures
`μₙ = (1 - 1/(n+1)) δ_0 + (1/(n+1)) δ_{n+1}` converge weakly to `δ_0`, and the single
`1`-Lipschitz (hence equicontinuous) function `f i x = x` is pointwise bounded at every `x`, yet
`∫ f i dμₙ - ∫ f i dδ_0 = 1` for all `n`. -/
theorem exists_not_uniform_integral_of_not_bounded :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) (f : ℕ → ℝ → ℝ),
      Tendsto μs atTop (𝓝 μ) ∧ Equicontinuous f ∧ (∀ x, BddAbove (Set.range fun i ↦ |f i x|)) ∧
      ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ i : ℕ, |∫ x, f i x ∂(μs n : Measure ℝ) - ∫ x, f i x ∂(μ : Measure ℝ)| < ε := by
  let f : ℕ → ℝ → ℝ := fun _ x ↦ x
  have hconv : Tendsto raoHeavyTailMeasure atTop (𝓝 raoLimMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hint (n : ℕ) : ∫ x, φ x ∂(raoHeavyTailMeasure n : Measure ℝ) =
        (1 - 1 / ((n : ℝ) + 1)) * φ 0 + (1 / ((n : ℝ) + 1)) * φ ((n : ℝ) + 1) := by
      have hn1 : raoTailCoeff n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
      simp only [raoHeavyTailMeasure, ProbabilityMeasure.coe_mk]
      have hi1 : Integrable φ
          ((((1 : ℝ≥0) - raoTailCoeff n : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
      have hi2 : Integrable φ (((raoTailCoeff n : ℝ≥0) : ℝ≥0∞) • Measure.dirac ((n : ℝ) + 1)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal,
        ENNReal.coe_toReal, NNReal.coe_sub hn1, NNReal.coe_one, coe_raoTailCoeff]
    simp_rw [hint]
    have h0 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * φ 0) atTop (𝓝 (1 * φ 0)) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ht.mul (tendsto_const_nhds (x := φ 0))
    have htail : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * φ ((n : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖φ‖ / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hn' : ‖φ‖ / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.2 hpos), one_div_mul_eq_div,
        div_lt_iff₀ hpos]
      have hbd : |φ ((n : ℝ) + 1)| ≤ ‖φ‖ := φ.norm_coe_le_norm _
      calc
        |φ ((n : ℝ) + 1)| ≤ ‖φ‖ := hbd
        _ = ε * (‖φ‖ / ε) := by field_simp [hε.ne']
        _ < ε * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left hn' hε
    simpa [raoLimMeasure, integral_dirac] using h0.add htail
  have hequi : Equicontinuous f := by
    intro x U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.1 hU
    refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy _ ↦ hUε ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    simpa only [f] using hy
  refine ⟨raoHeavyTailMeasure, raoLimMeasure, f, hconv, hequi, fun x ↦ ⟨|x|, by simp [f]⟩, ?_⟩
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (1 / 2) (by norm_num))
  have hspec := hN N le_rfl 0
  have hval : ∫ x, f 0 x ∂(raoHeavyTailMeasure N : Measure ℝ) = 1 := by
    simp only [raoHeavyTailMeasure, ProbabilityMeasure.coe_mk, f]
    have hi1 : Integrable (fun x : ℝ ↦ x)
        ((((1 : ℝ≥0) - raoTailCoeff N : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hi2 : Integrable (fun x : ℝ ↦ x)
        (((raoTailCoeff N : ℝ≥0) : ℝ≥0∞) • Measure.dirac ((N : ℝ) + 1)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      ENNReal.coe_toReal, coe_raoTailCoeff]
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div_mul_cancel hpos]
  have hval0 : ∫ x, f 0 x ∂(raoLimMeasure : Measure ℝ) = 0 := by
    simp [raoLimMeasure, f]
  rw [hval, hval0] at hspec
  norm_num at hspec

end Counterexamples

end MeasureTheory
