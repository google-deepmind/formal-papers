module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Weak Convergence of Pushforwards Along Compactly Converging Maps

This module proves that weak convergence of Borel probability measures on an open subset `D` of a
proper metric space is preserved under pushforward along continuous maps converging uniformly on
compact subsets of `D`, along any filter:

1. **Metric open-set cutoff exhaustion and pushforward stability**:
   - `MeasureTheory.exists_cutoff_exhaustion_isOpen`: compact cutoff exhaustion of an open
     subset `D` of a proper metric space by bounded continuous functions `0 ≤ χ k ≤ 1`.
   - `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact`: if
     `μs i → μ` weakly in `ProbabilityMeasure D` for an open subset `D ⊆ E` of a proper metric
     space and `f i → f₀` uniformly on compact subsets of `D`, then `(μs i).map (f i) → μ.map f₀`
     weakly along `l`.
   - `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_subset`:
     ambient-compact-subset formulation for `K ⊆ D` compact in `E`.
   - `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_univ`: global
     formulation on `ProbabilityMeasure E`.
   - `MeasureTheory.ProbabilityMeasure.tendsto_map_prod_of_tendstoUniformlyOn_compact`: joint
     product-measure pushforward stability `((μs i).prod (νs i)).map (F i) → (μ.prod ν).map F₀`
     for weakly convergent marginal families on proper metric spaces.

## Main declarations

* `MeasureTheory.exists_cutoff_exhaustion_isOpen`
* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact`
* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_subset`
* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_univ`
* `MeasureTheory.ProbabilityMeasure.tendsto_map_prod_of_tendstoUniformlyOn_compact`

## References

* Hiroki Kondo, Sachiko Nakajima, Makiko Sasada, *Ultra-Discretization of Yang-Baxter Maps,
  Probability Distributions and Independence Preserving Property*, arXiv:2504.21359 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory

/-- Every open subset `D` of a proper metric space `E` admits a sequence of compact subsets
`K k ⊆ D` and bounded continuous cutoff functions `χ k : E →ᵇ ℝ` with `0 ≤ χ k ≤ 1`,
`χ k = 0` outside `K k`, and `χ k x → 1` pointwise on `D`. -/
theorem exists_cutoff_exhaustion_isOpen {E : Type*} [MetricSpace E] [ProperSpace E]
    {D : Set E} (hD : IsOpen D) (x₀ : E) :
    ∃ (K : ℕ → Set E) (χ : ℕ → E →ᵇ ℝ),
      (∀ k, IsCompact (K k)) ∧
      (∀ k, K k ⊆ D) ∧
      (∀ k x, 0 ≤ χ k x) ∧
      (∀ k x, χ k x ≤ 1) ∧
      (∀ k x, x ∉ K k → χ k x = 0) ∧
      (∀ x ∈ D, Tendsto (fun k ↦ χ k x) atTop (𝓝 1)) := by
  by_cases hDc : Dᶜ = ∅
  · refine ⟨fun k ↦ Metric.closedBall x₀ ((k : ℝ) + 1),
      fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ max 0 (min 1 (((k : ℝ) + 1) - dist x x₀)))
        (by fun_prop) 1 (fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)),
      fun k ↦ isCompact_closedBall x₀ _,
      fun k x _ ↦ by
        by_contra hx
        have hmem : x ∈ (∅ : Set E) := hDc ▸ hx
        exact hmem,
      fun k x ↦ le_max_left _ _,
      fun k x ↦ max_le zero_le_one (min_le_left _ _),
      fun k x hx ↦ ?_,
      fun x _ ↦ ?_⟩
    · simp only [Metric.mem_closedBall, not_le] at hx
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · obtain ⟨N, hN⟩ := exists_nat_ge (dist x x₀)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hk_real : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hmin : min (1 : ℝ) (((k : ℝ) + 1) - dist x x₀) = 1 :=
        min_eq_left (by linarith)
      rw [hmin, max_eq_right zero_le_one]
  · have hDc_ne : Dᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp hDc
    refine ⟨fun k ↦ Metric.closedBall x₀ ((k : ℝ) + 1) ∩
        {x : E | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist x Dᶜ},
      fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ max 0 (min 1 (min (((k : ℝ) + 1) - dist x x₀)
          (((k : ℝ) + 1) * Metric.infDist x Dᶜ - 1))))
        (by fun_prop) 1 (fun x ↦ by
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)),
      fun k ↦ (isCompact_closedBall x₀ _).inter_right
        (isClosed_Ici.preimage (Metric.continuous_infDist_pt Dᶜ)),
      fun k x ⟨_, hx_dist⟩ ↦ ?_,
      fun k x ↦ le_max_left _ _,
      fun k x ↦ max_le zero_le_one (min_le_left _ _),
      fun k x hx ↦ ?_,
      fun x hxD ↦ ?_⟩
    · by_contra hxD
      have hzero : Metric.infDist x Dᶜ = 0 := Metric.infDist_zero_of_mem hxD
      simp only [Set.mem_ofPred] at hx_dist
      rw [hzero] at hx_dist
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred, not_and_or, not_le]
        at hx
      rcases hx with hdist | hinf
      · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
      · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hmul : ((k : ℝ) + 1) * Metric.infDist x Dᶜ < 1 := by
          calc ((k : ℝ) + 1) * Metric.infDist x Dᶜ
              < ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ := mul_lt_mul_of_pos_left hinf hk_pos
            _ = 1 := mul_inv_cancel₀ hk_pos.ne'
        exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    · have hx_not_clos : x ∉ closure Dᶜ := by
        rw [hD.isClosed_compl.closure_eq]
        exact fun h ↦ h hxD
      have hinf_pos : 0 < Metric.infDist x Dᶜ :=
        (Metric.infDist_pos_iff_notMem_closure hDc_ne).mp hx_not_clos
      obtain ⟨N, hN⟩ := exists_nat_ge (max (dist x x₀) (2 / Metric.infDist x Dᶜ))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hk_real : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1 : 1 ≤ ((k : ℝ) + 1) - dist x x₀ := by
        have := (le_max_left _ _).trans hN
        linarith
      have h2 : 1 ≤ ((k : ℝ) + 1) * Metric.infDist x Dᶜ - 1 := by
        have hdiv : 2 / Metric.infDist x Dᶜ ≤ (k : ℝ) + 1 := by
          have := (le_max_right _ _).trans hN
          linarith
        have hmul : 2 ≤ ((k : ℝ) + 1) * Metric.infDist x Dᶜ := by
          calc (2 : ℝ) = (2 / Metric.infDist x Dᶜ) * Metric.infDist x Dᶜ :=
                (div_mul_cancel₀ 2 hinf_pos.ne').symm
            _ ≤ ((k : ℝ) + 1) * Metric.infDist x Dᶜ :=
                mul_le_mul_of_nonneg_right hdiv hinf_pos.le
        linarith
      have hmin : min (1 : ℝ) (min (((k : ℝ) + 1) - dist x x₀)
          (((k : ℝ) + 1) * Metric.infDist x Dᶜ - 1)) = 1 :=
        min_eq_left (le_min h1 h2)
      rw [hmin, max_eq_right zero_le_one]

namespace ProbabilityMeasure

/-- **Weak convergence of pushforwards along compactly converging maps on open sets.**
Let `D ⊆ E` be an open subset of a proper metric space `E`, and let `Y` be a metric space equipped
with its Borel `σ`-algebra. If `μs i → μ` weakly in `ProbabilityMeasure D` along a filter `l`, and
continuous maps `f i : D → Y` converge uniformly on every compact subset of `D` to a continuous
map `f₀ : D → Y`, then `(μs i).map (f i) → μ.map f₀` weakly along `l`. -/
theorem tendsto_map_of_tendstoUniformlyOn_compact {ι E Y : Type*}
    [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set E} (hD : IsOpen D) {l : Filter ι}
    {μs : ι → ProbabilityMeasure D} {μ : ProbabilityMeasure D}
    (hμ : Tendsto μs l (𝓝 μ)) {f : ι → D → Y} {f₀ : D → Y}
    (hf : ∀ i, Continuous (f i)) (hf₀ : Continuous f₀)
    (hf_lim : ∀ K : Set D, IsCompact K → TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 (μ.map f₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hmain : Tendsto (fun i ↦ ∫ x : D, g (f₀ x) ∂(μs i : Measure D)) l
      (𝓝 (∫ x : D, g (f₀ x) ∂(μ : Measure D))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (g.compContinuous ⟨f₀, hf₀⟩)
  have hdiff : Tendsto
      (fun i ↦ (∫ x : D, g (f i x) ∂(μs i : Measure D)) - ∫ x : D, g (f₀ x) ∂(μs i : Measure D))
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hD_ne : Nonempty D := by
      by_contra h_empty
      rw [not_nonempty_iff] at h_empty
      have huniv : (μ : Measure D) Set.univ = 1 := IsProbabilityMeasure.measure_univ
      rw [Set.univ_eq_empty_iff.mpr h_empty, measure_empty] at huniv
      exact zero_ne_one huniv
    obtain ⟨x₀⟩ := hD_ne
    obtain ⟨K, χ, hK_comp, hK_sub, hχ_nonneg, hχ_le_one, hχ_zero, hχ_lim⟩ :=
      exists_cutoff_exhaustion_isOpen hD x₀.val
    let oneSubChi : ℕ → D →ᵇ ℝ := fun k ↦
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : D ↦ 1 - χ k x.val)
        (by fun_prop) 1 (fun x ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ_le_one k x.val))]
          linarith [hχ_nonneg k x.val])
    have hone_lim : Tendsto (fun k ↦ ∫ x : D, oneSubChi k x ∂(μ : Measure D)) atTop (𝓝 0) := by
      have hzero_int : (∫ _ : D, (0 : ℝ) ∂(μ : Measure D)) = 0 :=
        integral_zero (α := D) (G := ℝ)
      rw [← hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ : D ↦ (1 : ℝ))
        (fun k ↦ (oneSubChi k).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun k ↦ ae_of_all _ fun x ↦ by
          simp only [oneSubChi, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
            Real.norm_of_nonneg (sub_nonneg.mpr (hχ_le_one k x.val))]
          linarith [hχ_nonneg k x.val])
        (ae_of_all _ fun x ↦ by
          simp only [oneSubChi, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          simpa only [sub_self] using (tendsto_const_nhds (x :=
            (1 : ℝ))).sub (hχ_lim x.val x.property))
    set M : ℝ := ‖g‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hone_lim (ε / (8 * M)) (by positivity)).exists
    have hk_bound : ∫ x : D, oneSubChi k x ∂(μ : Measure D) < ε / (8 * M) := by
      have hnn : 0 ≤ ∫ x : D, oneSubChi k x ∂(μ : Measure D) :=
        integral_nonneg fun x ↦ sub_nonneg.mpr (hχ_le_one k x.val)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
      exact hk
    have hμ_chi : ∀ᶠ i in l, ∫ x : D, oneSubChi k x ∂(μs i : Measure D) < ε / (4 * M) := by
      have hlim_chi : Tendsto (fun i ↦ ∫ x : D, oneSubChi k x ∂(μs i : Measure D)) l
          (𝓝 (∫ x : D, oneSubChi k x ∂(μ : Measure D))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (oneSubChi k)
      refine (Metric.tendsto_nhds.mp hlim_chi (ε / (8 * M)) (by positivity)).mono fun i hi ↦ ?_
      have habs : |∫ x : D, oneSubChi k x ∂(μs i : Measure D) -
          ∫ x : D, oneSubChi k x ∂(μ : Measure D)| < ε / (8 * M) := by
        simpa only [Real.dist_eq] using hi
      have hsub := (abs_sub_lt_iff.mp habs).1
      have hsum : ε / (8 * M) + ε / (8 * M) = ε / (4 * M) := by field_simp; norm_num
      linarith
    set KD : Set D := ((↑) : D → E) ⁻¹' K k
    have hKD_comp : IsCompact KD :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (hK_comp k) (by simpa using hK_sub k)
    have hcomp_unif := (hKD_comp.image_of_continuousOn hf₀.continuousOn).comp_tendstoUniformlyOn
      (fun _ _ ↦ g.continuous.continuousAt) (hf_lim KD hKD_comp)
    have hunif_ev : ∀ᶠ i in l, ∀ x ∈ KD, dist (g (f₀ x)) (g (f i x)) < ε / 2 :=
      (Metric.tendstoUniformlyOn_iff.mp hcomp_unif) (ε / 2) (half_pos hε)
    filter_upwards [hμ_chi, hunif_ev] with i hi_chi hi_unif
    have hint_sub :
        (∫ x : D, g (f i x) ∂(μs i : Measure D)) - ∫ x : D, g (f₀ x) ∂(μs i : Measure D) =
          ∫ x : D, (g (f i x) - g (f₀ x)) ∂(μs i : Measure D) :=
      (integral_sub ((g.compContinuous ⟨f i, hf i⟩).integrable _)
        ((g.compContinuous ⟨f₀, hf₀⟩).integrable _)).symm
    rw [Real.dist_eq, sub_zero, hint_sub]
    have hnorm_le : ‖∫ x : D, (g (f i x) - g (f₀ x)) ∂(μs i : Measure D)‖ ≤
        ∫ x : D, (ε / 2 + 2 * M * oneSubChi k x) ∂(μs i : Measure D) := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (((g.compContinuous ⟨f i, hf i⟩).integrable _).sub
          ((g.compContinuous ⟨f₀, hf₀⟩).integrable _)).norm
        ((integrable_const (ε / 2)).add ((oneSubChi k).integrable _ |>.const_mul (2 * M)))
        fun x ↦ ?_)
      simp only [Real.norm_eq_abs, oneSubChi, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hsplit : |g (f i x) - g (f₀ x)| =
          χ k x.val * |g (f i x) - g (f₀ x)| + (1 - χ k x.val) * |g (f i x) - g (f₀ x)| := by
        ring
      rw [hsplit]
      have hterm1 : χ k x.val * |g (f i x) - g (f₀ x)| ≤ ε / 2 := by
        by_cases hxKD : x ∈ KD
        · have hdist : |g (f i x) - g (f₀ x)| < ε / 2 := by
            simpa only [Real.dist_eq, abs_sub_comm] using hi_unif x hxKD
          calc χ k x.val * |g (f i x) - g (f₀ x)|
              ≤ 1 * (ε / 2) :=
                mul_le_mul (hχ_le_one k x.val) hdist.le (abs_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
        · have hxK : x.val ∉ K k := hxKD
          rw [hχ_zero k x.val hxK, zero_mul]
          exact (half_pos hε).le
      have hterm2 : (1 - χ k x.val) * |g (f i x) - g (f₀ x)| ≤ 2 * M * (1 - χ k x.val) := by
        have hfg : |g (f i x) - g (f₀ x)| ≤ 2 * M := by
          calc |g (f i x) - g (f₀ x)|
              ≤ |g (f i x)| + |g (f₀ x)| := abs_sub _ _
            _ ≤ ‖g‖ + ‖g‖ :=
                add_le_add (g.norm_coe_le_norm (f i x)) (g.norm_coe_le_norm (f₀ x))
            _ ≤ 2 * M := by linarith
        rw [mul_comm (2 * M)]
        exact mul_le_mul_of_nonneg_left hfg (sub_nonneg.mpr (hχ_le_one k x.val))
      exact add_le_add hterm1 hterm2
    have hrhs_lt : ∫ x : D, (ε / 2 + 2 * M * oneSubChi k x) ∂(μs i : Measure D) < ε := by
      rw [integral_add (integrable_const (ε / 2)) ((oneSubChi k).integrable _ |>.const_mul (2 * M)),
        integral_const, integral_const_mul]
      have hone_prob : ((μs i : Measure D).real Set.univ) = 1 := by
        simp [Measure.real, IsProbabilityMeasure.measure_univ]
      rw [hone_prob, smul_eq_mul, one_mul]
      have h2 : 2 * M * ∫ x : D, oneSubChi k x ∂(μs i : Measure D) < ε / 2 := by
        calc 2 * M * ∫ x : D, oneSubChi k x ∂(μs i : Measure D)
            < 2 * M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hi_chi (by positivity)
          _ = ε / 2 := by field_simp; norm_num
      linarith
    exact hnorm_le.trans_lt hrhs_lt
  have hrew : (fun i ↦ ∫ y : Y, g y ∂((μs i).map (f i) : Measure Y)) =
      fun i ↦ ((∫ x : D, g (f i x) ∂(μs i : Measure D)) - ∫ x : D, g (f₀ x) ∂(μs i : Measure D)) +
        ∫ x : D, g (f₀ x) ∂(μs i : Measure D) := by
    ext i
    rw [toMeasure_map, integral_map (hf i).aemeasurable g.continuous.aestronglyMeasurable,
      sub_add_cancel]
  rw [hrew, toMeasure_map, integral_map hf₀.aemeasurable g.continuous.aestronglyMeasurable]
  simpa only [zero_add] using hdiff.add hmain

/-- Ambient-compact-subset version of `tendsto_map_of_tendstoUniformlyOn_compact`: if `f i → f₀`
uniformly on preimages of every compact subset `K ⊆ D` of the ambient proper metric space `E`,
then `(μs i).map (f i) → μ.map f₀` weakly along `l`. -/
theorem tendsto_map_of_tendstoUniformlyOn_compact_subset {ι E Y : Type*}
    [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set E} (hD : IsOpen D) {l : Filter ι}
    {μs : ι → ProbabilityMeasure D} {μ : ProbabilityMeasure D}
    (hμ : Tendsto μs l (𝓝 μ)) {f : ι → D → Y} {f₀ : D → Y}
    (hf : ∀ i, Continuous (f i)) (hf₀ : Continuous f₀)
    (hf_lim : ∀ K : Set E, IsCompact K → K ⊆ D → TendstoUniformlyOn f f₀ l ((↑) ⁻¹' K)) :
    Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 (μ.map f₀)) := by
  refine tendsto_map_of_tendstoUniformlyOn_compact hD hμ hf hf₀ fun KD hKD ↦ ?_
  have himg_comp : IsCompact (((↑) : D → E) '' KD) := hKD.image continuous_subtypeVal
  have himg_sub : ((↑) : D → E) '' KD ⊆ D := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  exact (hf_lim _ himg_comp himg_sub).mono (Set.subset_preimage_image _ _)

/-- Global version of `tendsto_map_of_tendstoUniformlyOn_compact` on `ProbabilityMeasure E` for a
proper metric space `E`. -/
theorem tendsto_map_of_tendstoUniformlyOn_compact_univ {ι E Y : Type*}
    [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμ : Tendsto μs l (𝓝 μ)) {f : ι → E → Y} {f₀ : E → Y}
    (hf : ∀ i, Continuous (f i)) (hf₀ : Continuous f₀)
    (hf_lim : ∀ K : Set E, IsCompact K → TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun i ↦ (μs i).map (f i)) l (𝓝 (μ.map f₀)) := by
  let e : (Set.univ : Set E) ≃ₜ E := Homeomorph.Set.univ E
  have hμ' : Tendsto (fun i ↦ (μs i).map (e.symm : E → Set.univ)) l
      (𝓝 (μ.map (e.symm : E → Set.univ))) :=
    (continuous_map e.symm.continuous).continuousAt.tendsto.comp hμ
  have hlim' : ∀ K : Set (Set.univ : Set E), IsCompact K →
      TendstoUniformlyOn (fun i x ↦ f i (e x)) (fun x ↦ f₀ (e x)) l K := fun K hK ↦ by
    have hcomp : IsCompact (e '' K) := hK.image e.continuous
    intro u hu
    filter_upwards [hf_lim (e '' K) hcomp u hu] with i hi x hx
    exact hi (e x) (Set.mem_image_of_mem e hx)
  have hpush := tendsto_map_of_tendstoUniformlyOn_compact isOpen_univ hμ'
    (fun i ↦ (hf i).comp e.continuous) (hf₀.comp e.continuous) hlim'
  have hlim_eq : (μ.map (e.symm : E → Set.univ)).map (f₀ ∘ e) = μ.map f₀ := by
    refine toMeasure_injective ?_
    simp only [toMeasure_map,
      Measure.map_map (hf₀.comp e.continuous).measurable e.symm.continuous.measurable]
    congr 1
  rw [hlim_eq] at hpush
  refine hpush.congr' (Eventually.of_forall fun i ↦ toMeasure_injective ?_)
  simp only [toMeasure_map,
    Measure.map_map ((hf i).comp e.continuous).measurable e.symm.continuous.measurable]
  congr 1

/-- Joint product-measure pushforward convergence: if `μs i → μ` weakly in `ProbabilityMeasure E₁`
and `νs i → ν` weakly in `ProbabilityMeasure E₂` along a filter `l` on proper metric spaces
`E₁, E₂`, and continuous maps `F i : E₁ × E₂ → Y` converge uniformly on every compact subset of
`E₁ × E₂` to a continuous map `F₀ : E₁ × E₂ → Y`, then
`((μs i).prod (νs i)).map (F i) → (μ.prod ν).map F₀` weakly along `l`. -/
theorem tendsto_map_prod_of_tendstoUniformlyOn_compact {ι E₁ E₂ Y : Type*}
    [MetricSpace E₁] [ProperSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [MetricSpace E₂] [ProperSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {μs : ι → ProbabilityMeasure E₁} {μ : ProbabilityMeasure E₁}
    {νs : ι → ProbabilityMeasure E₂} {ν : ProbabilityMeasure E₂}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    {F : ι → E₁ × E₂ → Y} {F₀ : E₁ × E₂ → Y}
    (hF : ∀ i, Continuous (F i)) (hF₀ : Continuous F₀)
    (hF_lim : ∀ K : Set (E₁ × E₂), IsCompact K → TendstoUniformlyOn F F₀ l K) :
    Tendsto (fun i ↦ ((μs i).prod (νs i)).map (F i)) l (𝓝 ((μ.prod ν).map F₀)) :=
  tendsto_map_of_tendstoUniformlyOn_compact_univ
    ((continuous_prod (α := E₁) (β := E₂)).continuousAt.tendsto.comp
      ((hμ.prodMk hν).mono_right nhds_prod_eq.ge))
    hF hF₀ hF_lim

end ProbabilityMeasure

end MeasureTheory
