module

public import PaperLib.Probability.SkorokhodSpace.SeparableMetric
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.SkorokhodSpace.Convergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Clopen

/-!
# Fixed Discontinuity Times and Prokhorov Convergence on `SkorokhodSpace E`

This module establishes fixed-discontinuity countability, finite-dimensional law uniqueness, and
Prokhorov weak convergence criteria on the half-line Skorokhod space
`ProbabilityTheory.SkorokhodSpace E` ($D([0, \infty), E)$) for separable metric and pseudometric
Borel state spaces $E$:

1. **Fixed discontinuity times and finite-dimensional uniqueness**: every path in
   `SkorokhodSpace E` is continuous at $0$, every finite Borel measure on `SkorokhodSpace E` has at
   most countably many fixed discontinuity times $t \in \mathbb{R}_{\ge 0}$ (none of which is $0$),
   and probability measures on `SkorokhodSpace E` are uniquely determined by their
   finite-dimensional distributions on any dense subset $T \subseteq \mathbb{R}_{\ge 0}$.
2. **Prokhorov finite-dimensional and clopen $\pi$-system convergence**: for a separable metric
   Borel space `E`, tightness together with convergence of finite-dimensional distributions on a
   co-countable time set (or convergence on finite-dimensional cylinders built from a clopen
   $\pi$-system generating `borel E` along strictly increasing time grids starting at $0$) implies
   weak convergence in `ProbabilityMeasure (SkorokhodSpace E)` and convergence in distribution.
3. **Non-vacuity witnesses**: concrete non-degenerate witnesses on `SkorokhodSpace (ℝ × ℝ)` and
   `SkorokhodSpace ℤ`.

## Main declarations

- **Fixed discontinuity times and law uniqueness**: `SkorokhodSpace.continuousAt_zero`,
  `SkorokhodSpace.zero_notMem_not_ae_continuousAt_eval`,
  `SkorokhodSpace.countable_not_ae_continuousAt_eval`,
  `SkorokhodSpace.measure_eq_of_cylindrical_of_separable`,
  `SkorokhodSpace.measure_eq_of_fin_eval_of_separable`,
  `SkorokhodSpace.measure_eq_of_map_eval_of_separable`,
  `SkorokhodSpace.measure_eq_of_map_eval_dense`.
- **Prokhorov convergence criteria**:
  `SkorokhodSpace.tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi_cocountable`,
  `SkorokhodSpace.tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi`,
  `SkorokhodSpace.tendstoInDistribution_of_isTightMeasureSet_of_fidi_cocountable`,
  `SkorokhodSpace.tendstoInDistribution_of_isTightMeasureSet_of_fidi`,
  `SkorokhodSpace.tendsto_probabilityMeasure_of_isTightMeasureSet_of_clopen_piSystem`.
- **Concrete witnesses**: `SkorokhodSpace.exists_distinct_jump_paths_prod_real`,
  `SkorokhodSpace.exists_tendsto_dirac_skorokhod_int_of_clopen_piSystem`.

## References

* Tyler Pierce, David Weisbart, *Brownian Motion in the $p$-Adic Integers is a Limit of Discrete
  Time Random Walks*, arXiv:2407.05561 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Fixed Discontinuity Times and Finite-Dimensional Law Uniqueness -/

section FixedDiscontinuitiesAndUniqueness

private lemma exists_delta_right_nnreal {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < (t : ℝ) + δ → dist (x s) (x t) < ε := by
  rcases Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t) ε hε with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun s hts hs ↦ ?_⟩
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simpa using hε
  · refine hδ_lt hlt ?_
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))]; linarith

private lemma exists_delta_left_nnreal {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : E, ∃ δ > 0, ∀ s : ℝ≥0, s < t → (t : ℝ) - δ < (s : ℝ) → dist (x s) L < ε := by
  rcases x.isCadlag.tendsto_nhdsLT t with ⟨L, hL⟩
  rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ, hδ, hδ_lt⟩
  refine ⟨L, δ, hδ, fun s hst hs ↦ hδ_lt hst ?_⟩
  rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hst))]; linarith

private def IsOscPartAt {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) (ε b : ℝ) (k : ℕ) (t : Fin (k + 2) → ℝ≥0) : Prop :=
  t 0 = 0 ∧ (t (Fin.last (k + 1)) : ℝ) = b ∧ StrictMono t ∧
    ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → dist (x u) (x v) < ε

private lemma snoc_isOscPartAt {E : Type*} [PseudoMetricSpace E]
    {x : SkorokhodSpace E} {ε b₀ : ℝ} {k : ℕ} {t : Fin (k + 2) → ℝ≥0}
    (ht : IsOscPartAt x ε b₀ k t) {b : ℝ≥0} (hb : t (Fin.last (k + 1)) < b)
    (hb_osc : ∀ u v : ℝ≥0, t (Fin.last (k + 1)) ≤ u → u < b →
      t (Fin.last (k + 1)) ≤ v → v < b → dist (x u) (x v) < ε) :
    IsOscPartAt x ε (b : ℝ) (k + 1) (Fin.snoc t b) := by
  have hcs : ∀ i : Fin (k + 2), (Fin.snoc t b : Fin (k + 3) → ℝ≥0) i.castSucc = t i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ≥0) b t i
  have hlast : (Fin.snoc t b : Fin (k + 3) → ℝ≥0) (Fin.last (k + 2)) = b :=
    Fin.snoc_last (α := fun _ ↦ ℝ≥0) b t
  refine ⟨by rw [← Fin.castSucc_zero, hcs, ht.1], congrArg NNReal.toReal hlast,
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ Fin.lastCases
      (by rw [Fin.succ_last, hlast, hcs]; exact hb)
      (fun i ↦ by rw [Fin.succ_castSucc, hcs, hcs]; exact ht.2.2.1 i.castSucc_lt_succ) j,
    fun j ↦ Fin.lastCases
      (fun u v hu1 hu2 hv1 hv2 ↦ by
        rw [hcs] at hu1 hv1; rw [Fin.succ_last, hlast] at hu2 hv2
        exact hb_osc u v hu1 hu2 hv1 hv2)
      (fun i u v hu1 hu2 hv1 hv2 ↦ by
        rw [hcs] at hu1 hv1; rw [Fin.succ_castSucc, hcs] at hu2 hv2
        exact ht.2.2.2 i u v hu1 hu2 hv1 hv2)
      j⟩

private lemma exists_osc_partition_Iic {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = T ∧ StrictMono t ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (x u) (x v) < ε := by
  let A : Set ℝ := {b | 0 < b ∧ b ≤ (T : ℝ) ∧ ∃ k t, IsOscPartAt x ε b k t}
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hA_ne : A.Nonempty := by
    rcases exists_delta_right_nnreal x 0 (half_pos hε) with ⟨δ, hδ, hδ_lt⟩
    let d : ℝ := min δ (T : ℝ)
    have hd_pos : 0 < d := lt_min hδ hT_pos
    let dN : ℝ≥0 := ⟨d, hd_pos.le⟩
    refine ⟨d, hd_pos, min_le_right δ (T : ℝ), 0, ![0, dN], rfl, rfl,
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hd_pos,
      fun j u v _ hu2 _ hv2 ↦ by
        fin_cases j
        have hu' : (u : ℝ) < d := NNReal.coe_lt_coe.mpr hu2
        have hv' : (v : ℝ) < d := NNReal.coe_lt_coe.mpr hv2
        have hu := hδ_lt u zero_le (by simp; linarith [min_le_left δ (T : ℝ)])
        have hv := hδ_lt v zero_le (by simp; linarith [min_le_left δ (T : ℝ)])
        linarith [dist_triangle_right (x u) (x v) (x 0)]⟩
  have hA_bdd : BddAbove A := ⟨(T : ℝ), fun _ hb ↦ hb.2.1⟩
  let tStar : ℝ := sSup A
  have htStar_pos : 0 < tStar := by
    rcases hA_ne with ⟨b₀, hb₀⟩; exact hb₀.1.trans_le (le_csSup hA_bdd hb₀)
  have htStar_le : tStar ≤ (T : ℝ) := csSup_le hA_ne fun _ hb ↦ hb.2.1
  let tStarN : ℝ≥0 := ⟨tStar, htStar_pos.le⟩
  have htStar_mem : tStar ∈ A := by
    rcases exists_delta_left_nnreal x tStarN (half_pos hε) with ⟨L, δ₁, hδ₁, hδ₁_lt⟩
    rcases exists_lt_of_lt_csSup hA_ne (sub_lt_self tStar hδ₁) with ⟨b, hbA, hb_gt⟩
    rcases eq_or_lt_of_le (le_csSup hA_bdd hbA) with rfl | hb_lt
    · exact hbA
    · rcases hbA with ⟨_, _, k, t, ht⟩
      refine ⟨htStar_pos, htStar_le, k + 1, Fin.snoc t tStarN, snoc_isOscPartAt ht
        (by rw [← NNReal.coe_lt_coe, ht.2.1]; exact hb_lt) fun u v hu1 hu2 hv1 hv2 ↦ by
          have hu1' : b ≤ (u : ℝ) := by rw [← ht.2.1]; exact NNReal.coe_le_coe.mpr hu1
          have hv1' : b ≤ (v : ℝ) := by rw [← ht.2.1]; exact NNReal.coe_le_coe.mpr hv1
          have hu := hδ₁_lt u hu2 (by change tStar - δ₁ < (u : ℝ); linarith)
          have hv := hδ₁_lt v hv2 (by change tStar - δ₁ < (v : ℝ); linarith)
          linarith [dist_triangle_right (x u) (x v) L]⟩
  have htStar_eq_T : tStar = (T : ℝ) := by
    by_contra hne
    have htStar_lt : tStar < (T : ℝ) := lt_of_le_of_ne htStar_le hne
    rcases exists_delta_right_nnreal x tStarN (half_pos hε) with ⟨δ₂, hδ₂, hδ₂_lt⟩
    let d₂ : ℝ := min δ₂ ((T : ℝ) - tStar)
    have hd₂_pos : 0 < d₂ := lt_min hδ₂ (sub_pos.mpr htStar_lt)
    have hnext_le : tStar + d₂ ≤ (T : ℝ) := by linarith [min_le_right δ₂ ((T : ℝ) - tStar)]
    rcases htStar_mem with ⟨_, _, k, t, ht⟩
    let nextN : ℝ≥0 := ⟨tStar + d₂, by linarith⟩
    have hlt_d₂ : tStar < tStar + d₂ := lt_add_of_pos_right tStar hd₂_pos
    have hmem : tStar + d₂ ∈ A :=
      ⟨by linarith, hnext_le, k + 1, Fin.snoc t nextN,
        snoc_isOscPartAt ht (NNReal.coe_lt_coe.mp (by rw [ht.2.1]; exact hlt_d₂))
          fun u v hu1 hu2 hv1 hv2 ↦ by
            have hu1' : tStarN ≤ u := NNReal.coe_le_coe.mp
              (by change tStar ≤ (u : ℝ); rw [← ht.2.1]; exact NNReal.coe_le_coe.mpr hu1)
            have hv1' : tStarN ≤ v := NNReal.coe_le_coe.mp
              (by change tStar ≤ (v : ℝ); rw [← ht.2.1]; exact NNReal.coe_le_coe.mpr hv1)
            have hu2' : (u : ℝ) < tStar + d₂ := NNReal.coe_lt_coe.mpr hu2
            have hv2' : (v : ℝ) < tStar + d₂ := NNReal.coe_lt_coe.mpr hv2
            have hu := hδ₂_lt u hu1' (by
              change (u : ℝ) < tStar + δ₂; linarith [min_le_left δ₂ ((T : ℝ) - tStar)])
            have hv := hδ₂_lt v hv1' (by
              change (v : ℝ) < tStar + δ₂; linarith [min_le_left δ₂ ((T : ℝ) - tStar)])
            linarith [dist_triangle_right (x u) (x v) (x tStarN)]⟩
    linarith [le_csSup hA_bdd hmem]
  rcases htStar_mem with ⟨_, _, k, t, ht⟩
  exact ⟨k, t, ht.1, NNReal.coe_injective (ht.2.1.trans htStar_eq_T), ht.2.2.1, ht.2.2.2⟩

private lemma exists_mem_Ico_of_partition {k : ℕ} {t : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx_lt : x < t (Fin.last (k + 1))) :
    ∃ j : Fin (k + 1), t j.castSucc ≤ x ∧ x < t j.succ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ t i ≤ x
  have h0S : (0 : Fin (k + 2)) ∈ S := by simp [S, ht0, hx0]
  let m : Fin (k + 2) := S.max' ⟨0, h0S⟩
  have hm_le : t m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge
    rw [le_antisymm (Fin.le_last m) hge] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.val, hm_lt⟩
  have hj_cast : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hj_cast.symm ▸ hm_le, ?_⟩
  by_contra! hle
  have hle_max : j.succ ≤ m :=
    Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  exact not_lt_of_ge hle_max (hj_cast ▸ j.castSucc_lt_succ)

/-- Every path in `SkorokhodSpace E` is continuous at $0 \in \mathbb{R}_{\ge 0}$, since $0$ is the
left endpoint of $\mathbb{R}_{\ge 0}$ and every path is right-continuous at $0$. -/
theorem continuousAt_zero {E : Type*} [TopologicalSpace E] (x : SkorokhodSpace E) :
    ContinuousAt x 0 := by
  have hci : ContinuousWithinAt x (Set.Ici (0 : ℝ≥0)) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous 0)
  have huniv : Set.Ici (0 : ℝ≥0) = Set.univ := by ext t; simp
  rwa [huniv, continuousWithinAt_univ] at hci

/-- The origin $0 \in \mathbb{R}_{\ge 0}$ is never a fixed discontinuity time of any Borel measure
on `SkorokhodSpace E`. -/
theorem zero_notMem_not_ae_continuousAt_eval {E : Type*} [TopologicalSpace E]
    [MeasurableSpace (SkorokhodSpace E)] (μ : Measure (SkorokhodSpace E)) :
    (0 : ℝ≥0) ∉ {t : ℝ≥0 | ¬ ∀ᵐ (x : SkorokhodSpace E) ∂μ, ContinuousAt (x : ℝ≥0 → E) t} := by
  simp only [mem_ofPred_eq, not_not]
  exact Eventually.of_forall continuousAt_zero

private noncomputable def leftApproxNNReal (t : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal ((t : ℝ) - 1 / ((k : ℝ) + 1))

private lemma tendsto_leftApproxNNReal {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (leftApproxNNReal t) atTop (𝓝[<] t) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hsub : Tendsto (fun k : ℕ ↦ (t : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
    have hcomp : (Real.toNNReal ∘ fun k : ℕ ↦ (t : ℝ) - 1 / ((k : ℝ) + 1)) = leftApproxNNReal t :=
      funext fun _ ↦ rfl
    rw [← hcomp]
    simpa [Real.toNNReal_coe] using
      continuous_real_toNNReal.continuousAt.tendsto.comp hsub
  · filter_upwards [hinv.eventually (Iio_mem_nhds (NNReal.coe_pos.mpr ht))] with k hk
    rw [Set.mem_Iio, ← NNReal.coe_lt_coe, leftApproxNNReal,
      Real.coe_toNNReal _ (sub_nonneg.mpr hk.le)]
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]

private noncomputable def jumpDist {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun k : ℕ ↦ dist (x t) (x (leftApproxNNReal t k))

private lemma tendsto_jumpDist {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) {t : ℝ≥0} (ht : 0 < t) :
    ∃ L : E, Tendsto x (𝓝[<] t) (𝓝 L) ∧
      Tendsto (fun k : ℕ ↦ dist (x t) (x (leftApproxNNReal t k))) atTop (𝓝 (dist (x t) L)) ∧
      jumpDist x t = dist (x t) L := by
  rcases x.isCadlag.tendsto_nhdsLT t with ⟨L, hL⟩
  have hdist : Tendsto (fun k : ℕ ↦ dist (x t) (x (leftApproxNNReal t k))) atTop
      (𝓝 (dist (x t) L)) :=
    tendsto_const_nhds.dist (hL.comp (tendsto_leftApproxNNReal ht))
  exact ⟨L, hL, hdist, hdist.limUnder_eq⟩

private lemma measurable_jumpDist {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace E ↦ jumpDist x t) := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [show (fun x : SkorokhodSpace E ↦ jumpDist x 0) = fun _ ↦ 0 by
      ext x; rw [jumpDist, show (fun k : ℕ ↦ dist (x 0) (x (leftApproxNNReal 0 k))) = fun _ ↦ 0 by
        ext k
        have hlk : leftApproxNNReal 0 k = 0 := by
          dsimp only [leftApproxNNReal]; rw [NNReal.coe_zero, zero_sub]
          exact Real.toNNReal_of_nonpos (neg_nonpos.mpr (by positivity))
        simp [hlk]]
      exact tendsto_const_nhds.limUnder_eq]
    exact measurable_const
  · refine measurable_of_tendsto_metrizable
      (f := fun k (x : SkorokhodSpace E) ↦ dist (x t) (x (leftApproxNNReal t k)))
      (fun k ↦ continuous_dist.measurable.comp
        ((measurable_eval_of_separable t).prodMk
          (measurable_eval_of_separable (leftApproxNNReal t k))))
      (tendsto_pi_nhds.mpr fun x ↦ by
        rcases tendsto_jumpDist x ht with ⟨L, _, hdist, heq⟩; rwa [heq])

private lemma continuousAt_iff_jumpDist_eq_zero {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousAt x t ↔ jumpDist x t = 0 := by
  rcases tendsto_jumpDist x ht with ⟨L, hL, _, heq⟩
  rw [heq]
  refine ⟨fun hc ↦ ?_, fun h0 ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have h1 : Tendsto (fun s ↦ dist (x t) (x s)) (𝓝[<] t) (𝓝 (dist (x t) (x t))) :=
      tendsto_const_nhds.dist (hc.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun s ↦ dist (x t) (x s)) (𝓝[<] t) (𝓝 (dist (x t) L)) :=
      tendsto_const_nhds.dist hL
    simpa using tendsto_nhds_unique h2 h1
  · rcases Metric.tendsto_nhdsWithin_nhds.mp hL ε hε with ⟨δ₁, hδ₁, h1⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t) ε hε with ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hLt : dist (x s) L < ε := h1 hlt (hs.trans_le (min_le_left _ _))
      linarith [dist_triangle_right (x s) (x t) L, dist_comm (x t) L]
    · simpa using hε
    · exact h2 hgt (hs.trans_le (min_le_right _ _))

private lemma finite_jumpDist_ge_on_Iic {E : Type*} [PseudoMetricSpace E]
    (x : SkorokhodSpace E) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ≥0 | 0 < t ∧ t ≤ T ∧ ε ≤ jumpDist x t}.Finite := by
  rcases exists_osc_partition_Iic x (show (0 : ℝ≥0) < T + 1 by positivity) (half_pos hε) with
    ⟨k, s, hs0, hs_last, _, hosc⟩
  refine (Set.finite_range s).subset fun t ⟨ht0, htT, htε⟩ ↦ ?_
  by_contra hnot
  have ht_lt : (t : ℝ) < (s (Fin.last (k + 1)) : ℝ) := by
    rw [hs_last]; push_cast; linarith [NNReal.coe_le_coe.mpr htT]
  rcases exists_mem_Ico_of_partition (t := fun i ↦ (s i : ℝ)) (by simp [hs0])
      t.val_nonneg ht_lt with
    ⟨j, hj1, hj2⟩
  have hj1' : s j.castSucc ≤ t := NNReal.coe_le_coe.mp hj1
  have hj2' : t < s j.succ := NNReal.coe_lt_coe.mp hj2
  have hj1_lt : s j.castSucc < t := lt_of_le_of_ne hj1' fun h ↦ hnot ⟨j.castSucc, h⟩
  rcases tendsto_jumpDist x ht0 with ⟨L, _, hdist, heq⟩
  have hle : dist (x t) L ≤ ε / 2 := le_of_tendsto hdist <| by
    filter_upwards [(tendsto_leftApproxNNReal ht0).eventually (Ioo_mem_nhdsLT hj1_lt)] with m hm
    exact (hosc j t (leftApproxNNReal t m) hj1' hj2' hm.1.le (hm.2.trans hj2')).le
  linarith [heq ▸ htε]

/-- Every finite Borel measure on `SkorokhodSpace E` (with `E` separable pseudometric Borel) has at
most countably many fixed discontinuity times $t \in \mathbb{R}_{\ge 0}$. -/
theorem countable_not_ae_continuousAt_eval {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure (SkorokhodSpace E)) [IsFiniteMeasure μ] :
    {t : ℝ≥0 | ¬ ∀ᵐ (x : SkorokhodSpace E) ∂μ, ContinuousAt (x : ℝ≥0 → E) t}.Countable := by
  let T (N m r : ℕ) : Set ℝ≥0 :=
    {t : ℝ≥0 | 0 < t ∧ t ≤ (N : ℝ≥0) ∧
      1 / ((r : ℝ) + 1) ≤ μ.real {x : SkorokhodSpace E | 1 / ((m : ℝ) + 1) ≤ jumpDist x t}}
  have hsub : {t : ℝ≥0 | ¬ ∀ᵐ (x : SkorokhodSpace E) ∂μ, ContinuousAt (x : ℝ≥0 → E) t} ⊆
      ⋃ N : ℕ, ⋃ m : ℕ, ⋃ r : ℕ, T N m r := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne zero_le fun h0 ↦
      zero_notMem_not_ae_continuousAt_eval μ (h0 ▸ ht)
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hneq : μ (⋃ m : ℕ, {x : SkorokhodSpace E | 1 / ((m : ℝ) + 1) ≤ jumpDist x t}) ≠ 0 := by
      have hunion : (⋃ m : ℕ, {x : SkorokhodSpace E | 1 / ((m : ℝ) + 1) ≤ jumpDist x t}) =
          {x : SkorokhodSpace E | ¬ ContinuousAt (x : ℝ≥0 → E) t} := by
        ext x
        simp only [mem_iUnion, mem_ofPred_eq, continuousAt_iff_jumpDist_eq_zero x ht0]
        rcases tendsto_jumpDist x ht0 with ⟨L, _, _, heq⟩; rw [heq]
        refine ⟨fun ⟨m, hm⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
        · rw [h0] at hm; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
          exact ⟨m, hm.le⟩
      rw [hunion]; simpa [ae_iff] using ht
    obtain ⟨m, hm_ne⟩ :
        ∃ m : ℕ, μ {x : SkorokhodSpace E | 1 / ((m : ℝ) + 1) ≤ jumpDist x t} ≠ 0 := by
      by_contra! hall; exact hneq (measure_iUnion_null hall)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hm_ne (measure_ne_top μ _))
    exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨r, ht0, hN, hr.le⟩⟩⟩
  refine (Set.countable_iUnion fun N ↦ Set.countable_iUnion fun m ↦ Set.countable_iUnion fun r ↦
    Set.Finite.countable ?_).mono hsub
  by_contra hinf
  have : Infinite (T N m r) := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ T N m r := Infinite.natEmbedding (T N m r)
  let seq (k : ℕ) : ℝ≥0 := (emb k).val
  let A (k : ℕ) : Set (SkorokhodSpace E) := {x | 1 / ((m : ℝ) + 1) ≤ jumpDist x (seq k)}
  let B (K : ℕ) : Set (SkorokhodSpace E) := ⋃ k : ℕ, ⋃ (_ : K ≤ k), A k
  have hB_meas : ∀ K, NullMeasurableSet (B K) μ := fun K ↦
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (measurable_jumpDist (seq k))).nullMeasurableSet
  have hB_anti : Antitone B := fun _ _ hKM _ hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hk⟩; rcases mem_iUnion.mp hk with ⟨hkM, hxk⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hKM.trans hkM, hxk⟩⟩
  have hlb : ∀ K, ENNReal.ofReal (1 / ((r : ℝ) + 1)) ≤ μ (B K) := fun K ↦ by
    have hsubK : A K ⊆ B K := fun x hx ↦ mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
    exact (ENNReal.ofReal_le_ofReal (emb K).property.2.2).trans
      (by rw [MeasureTheory.ofReal_measureReal]; exact measure_mono hsubK)
  have hinter_pos : 0 < μ (⋂ K, B K) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
    (ge_of_tendsto (tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top μ _⟩)
      (Eventually.of_forall hlb))
  obtain ⟨x, hx⟩ : (⋂ K, B K).Nonempty := nonempty_of_measure_ne_zero hinter_pos.ne'
  have hinf_k : {k : ℕ | x ∈ A k}.Infinite := Set.infinite_of_forall_exists_gt fun K ↦ by
    rcases mem_iUnion.mp (mem_iInter.mp hx (K + 1)) with ⟨k, hk⟩
    rcases mem_iUnion.mp hk with ⟨hkK, hxk⟩; exact ⟨k, hxk, by omega⟩
  have hseq_inj : Function.Injective seq := fun _ _ h ↦ emb.injective (Subtype.ext h)
  exact (hinf_k.image hseq_inj.injOn)
    ((finite_jumpDist_ge_on_Iic x (N : ℝ≥0) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).subset
      (by rintro _ ⟨k, hxk, rfl⟩; exact ⟨(emb k).property.1, (emb k).property.2.1, hxk⟩))

private def finDimCylinderSetsOf (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    Set (Set (SkorokhodSpace E)) :=
  {S | ∃ (n : ℕ) (_ : 1 ≤ n) (t : Fin n → ℝ≥0) (_ : StrictMono t) (B : Set (Fin n → E)),
    MeasurableSet B ∧ S = {x : SkorokhodSpace E | (fun i ↦ x (t i)) ∈ B}}

private lemma isPiSystem_finDimCylinderSetsOf (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    IsPiSystem (finDimCylinderSetsOf E) := by
  classical
  rintro S₁ ⟨n₁, hn₁, t₁, _, B₁, hB₁, rfl⟩ S₂ ⟨n₂, _, t₂, _, B₂, hB₂, rfl⟩ _
  let F : Finset ℝ≥0 := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have hF_ne : F.Nonempty :=
    ⟨t₁ ⟨0, hn₁⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem t₁ (Finset.mem_univ _))⟩
  let u : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let idx₁ : Fin n₁ → Fin F.card := fun i ↦
    u.symm ⟨t₁ i, Finset.mem_union_left _ (Finset.mem_image_of_mem t₁ (Finset.mem_univ i))⟩
  let idx₂ : Fin n₂ → Fin F.card := fun j ↦
    u.symm ⟨t₂ j, Finset.mem_union_right _ (Finset.mem_image_of_mem t₂ (Finset.mem_univ j))⟩
  have hp₁ : Measurable (fun w : Fin F.card → E ↦ fun i ↦ w (idx₁ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (idx₁ i)
  have hp₂ : Measurable (fun w : Fin F.card → E ↦ fun j ↦ w (idx₂ j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (idx₂ j)
  refine ⟨F.card, Finset.Nonempty.card_pos hF_ne, fun k ↦ (u k).val, fun _ _ h ↦ u.strictMono h,
    (fun w i ↦ w (idx₁ i)) ⁻¹' B₁ ∩ (fun w j ↦ w (idx₂ j)) ⁻¹' B₂,
    (hp₁ hB₁).inter (hp₂ hB₂), ?_⟩
  have hidx₁ : ∀ i, (u (idx₁ i)).val = t₁ i := fun i ↦ congrArg Subtype.val (u.apply_symm_apply _)
  have hidx₂ : ∀ j, (u (idx₂ j)).val = t₂ j := fun j ↦ congrArg Subtype.val (u.apply_symm_apply _)
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hidx₁, hidx₂]

private lemma measurable_eval_cylindrical {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (t : ℝ≥0) :
    @Measurable (SkorokhodSpace E) E (cylindricalSigmaAlgebra E) inferInstance
      (fun x : SkorokhodSpace E ↦ x t) := by
  rw [cylindricalSigmaAlgebra_def]
  exact Measurable.of_comap_le (le_iSup
    (fun s : ℝ≥0 ↦ MeasurableSpace.comap (fun x : SkorokhodSpace E ↦ x s) inferInstance) t)

private lemma generateFrom_finDimCylinderSetsOf_eq (E : Type*) [TopologicalSpace E]
    [MeasurableSpace E] :
    MeasurableSpace.generateFrom (finDimCylinderSetsOf E) = cylindricalSigmaAlgebra E := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, _, t, _, B, hB, rfl⟩
    have hm : @Measurable (SkorokhodSpace E) (Fin n → E) (cylindricalSigmaAlgebra E) inferInstance
        (fun x i ↦ x (t i)) :=
      @Measurable.of_eval (SkorokhodSpace E) (Fin n) (fun _ ↦ E) (cylindricalSigmaAlgebra E) _ _
        fun i ↦ measurable_eval_cylindrical (t i)
    exact hm hB
  · rw [cylindricalSigmaAlgebra_def]
    refine iSup_le fun t₀ ↦ ?_
    rintro _ ⟨A, hA, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨1, le_rfl, fun _ ↦ t₀, fun i j hij ↦ (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim,
        (fun w : Fin 1 → E ↦ w 0) ⁻¹' A, measurable_pi_apply 0 hA, by ext x; simp⟩

/-- Uniqueness of Borel probability measures on `SkorokhodSpace E`: for any separable pseudometric
Borel space `E`, two probability measures agreeing on all finite-dimensional cylinder sets over
strictly increasing time grids $0 \le t_1 < \dots < t_n$ in $\mathbb{R}_{\ge 0}$ are equal. -/
theorem measure_eq_of_cylindrical_of_separable {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure (SkorokhodSpace E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → ℝ≥0), StrictMono t →
      ∀ (B : Set (Fin n → E)), MeasurableSet B →
        μ {x : SkorokhodSpace E | (fun i ↦ x (t i)) ∈ B} =
          ν {x : SkorokhodSpace E | (fun i ↦ x (t i)) ∈ B}) :
    μ = ν := by
  refine ext_of_generate_finite (finDimCylinderSetsOf E)
    (instMeasurableSpace_eq_cylindricalSigmaAlgebra.trans
      (generateFrom_finDimCylinderSetsOf_eq E).symm)
    (isPiSystem_finDimCylinderSetsOf E) ?_ (by simp)
  rintro _ ⟨n, hn, t, ht, B, hB, rfl⟩; exact h n hn t ht B hB

/-- Uniqueness of Borel probability measures on `SkorokhodSpace E` agreeing on all
finite-dimensional cylinder sets without ordering restriction on the time tuple. -/
theorem measure_eq_of_fin_eval_of_separable {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure (SkorokhodSpace E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin n → ℝ≥0) (B : Set (Fin n → E)), MeasurableSet B →
      μ {x : SkorokhodSpace E | (fun i ↦ x (t i)) ∈ B} =
        ν {x : SkorokhodSpace E | (fun i ↦ x (t i)) ∈ B}) :
    μ = ν :=
  measure_eq_of_cylindrical_of_separable fun n _ t _ B hB ↦ h n t B hB

/-- Uniqueness of Borel probability measures on `SkorokhodSpace E` with identical
finite-dimensional pushforward distributions. -/
theorem measure_eq_of_map_eval_of_separable {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure (SkorokhodSpace E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin n → ℝ≥0),
      μ.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)) =
        ν.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i))) :
    μ = ν := by
  refine measure_eq_of_cylindrical_of_separable fun n _ t _ B hB ↦ ?_
  have hmap : Measurable (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)) :=
    Measurable.of_eval fun i ↦ measurable_eval_of_separable (t i)
  simpa [Measure.map_apply hmap hB, Set.preimage] using congrArg (fun m ↦ m B) (h n t)

/-- **Dense finite-dimensional law uniqueness on $D([0, \infty), E)$**: for any separable metric
Borel space `E`, two Borel probability measures on `SkorokhodSpace E` whose finite-dimensional
distributions agree on a dense subset $T \subseteq \mathbb{R}_{\ge 0}$ are equal. -/
theorem measure_eq_of_map_eval_dense {E : Type*} [MetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure (SkorokhodSpace E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : Set ℝ≥0} (hT_dense : Dense T)
    (h : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ i, t i ∈ T) →
      μ.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)) =
        ν.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i))) :
    μ = ν := by
  refine measure_eq_of_map_eval_of_separable fun k t ↦ ?_
  have hex : ∀ (n : ℕ) (i : Fin k), ∃ s : ℝ≥0, s ∈ T ∧ t i < s ∧
      (s : ℝ) < (t i : ℝ) + 1 / ((n : ℝ) + 1) := fun n i ↦ by
    let b : ℝ≥0 := t i + 1 / ((n : ℝ≥0) + 1)
    have hne : (Set.Ioo (t i) b).Nonempty := ⟨t i + 1 / (2 * ((n : ℝ≥0) + 1)),
      lt_add_of_pos_right _ (by positivity), by
        dsimp only [b]; rw [← NNReal.coe_lt_coe]; push_cast
        have : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith⟩
    rcases hT_dense.inter_open_nonempty (Set.Ioo (t i) b) isOpen_Ioo hne with ⟨s, hsIoo, hsT⟩
    exact ⟨s, hsT, hsIoo.1, by simpa [b] using NNReal.coe_lt_coe.mpr hsIoo.2⟩
  choose s hsT hs_gt hs_lt using hex
  have hpoint : ∀ x : SkorokhodSpace E,
      Tendsto (fun n i ↦ x (s n i)) atTop (𝓝 (fun i ↦ x (t i))) := fun x ↦
    tendsto_pi_nhds.mpr fun i ↦
      (x.isRightContinuous (t i)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          rw [← NNReal.tendsto_coe]
          refine tendsto_sub_nhds_zero_iff.mp
            (squeeze_zero_norm' (a := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ?_
              tendsto_one_div_add_atTop_nhds_zero_nat)
          filter_upwards with n
          rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hs_gt n i)))]
          linarith [hs_lt n i])
          (Eventually.of_forall fun n ↦ hs_gt n i))
  have hms : ∀ n, Measurable (fun x : SkorokhodSpace E ↦ fun i ↦ x (s n i)) := fun n ↦
    Measurable.of_eval fun i ↦ measurable_eval_of_separable (s n i)
  have hmt : Measurable (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)) :=
    Measurable.of_eval fun i ↦ measurable_eval_of_separable (t i)
  have hμ := (tendstoInDistribution_of_ae_tendsto (μ' := μ) (fun n ↦ (hms n).aemeasurable)
    hmt.aemeasurable (Eventually.of_forall hpoint)).tendsto
  have hν := (tendstoInDistribution_of_ae_tendsto (μ' := ν) (fun n ↦ (hms n).aemeasurable)
    hmt.aemeasurable (Eventually.of_forall hpoint)).tendsto
  rw [show (fun n ↦ (Measure.map (fun x i ↦ x (s n i)) μ).toProbabilityMeasure) =
      fun n ↦ (Measure.map (fun x i ↦ x (s n i)) ν).toProbabilityMeasure by
    funext n; congr 1; exact h k (s n) (hsT n)] at hμ
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hμ hν)

end FixedDiscontinuitiesAndUniqueness

/-! ### 2. Prokhorov Finite-Dimensional and Clopen $\pi$-System Convergence -/

section ProkhorovConvergence

private lemma dense_of_countable_compl_nnreal {S : Set ℝ≥0} (hS : Sᶜ.Countable) : Dense S := by
  rw [show S = ⋂ x ∈ Sᶜ, ({x} : Set ℝ≥0)ᶜ by
    ext y; simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun hy x hx hxy ↦ hx (hxy ▸ hy), fun h ↦ by_contra fun hy ↦ h y hy rfl⟩]
  exact dense_biInter_of_isOpen (fun _ _ ↦ isClosed_singleton.isOpen_compl) hS fun x _ ↦
    dense_compl_singleton x

/-- **Prokhorov weak convergence on `SkorokhodSpace E` (co-countable fidi version)**: for a
separable metric Borel space `E`, if a sequence `μs` of probability measures on `SkorokhodSpace E`
is tight and its finite-dimensional distributions converge weakly to those of `μ` on a co-countable
set $T \subseteq \mathbb{R}_{\ge 0}$, then `μs` converges weakly to `μ`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi_cocountable
    {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure (SkorokhodSpace E)} {μ : ProbabilityMeasure (SkorokhodSpace E)}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (SkorokhodSpace E))))
    {T : Set ℝ≥0} (hT_count : Tᶜ.Countable)
    (hfidi : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ i, t i ∈ T) →
      Tendsto (fun n ↦ (μs n).map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)))
        atTop (𝓝 (μ.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i))))) :
    Tendsto μs atTop (𝓝 μ) := by
  let _ : PseudoMetricSpace (SkorokhodSpace E) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace E)
  let _ : PseudoMetricSpace (ProbabilityMeasure (SkorokhodSpace E)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (SkorokhodSpace E))
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight
    fun φ ν hφ hν ↦ ?_
  refine ProbabilityMeasure.toMeasure_injective ?_
  let D : Set ℝ≥0 :=
    {t : ℝ≥0 | ¬ ∀ᵐ (x : SkorokhodSpace E) ∂(ν : Measure (SkorokhodSpace E)),
      ContinuousAt (x : ℝ≥0 → E) t}
  let S : Set ℝ≥0 := T \ D
  have hS_dense : Dense S := dense_of_countable_compl_nnreal <|
    (hT_count.union (countable_not_ae_continuousAt_eval (ν : Measure (SkorokhodSpace E)))).mono
      fun t ht ↦ by
        simp only [S, mem_compl_iff, Set.mem_sdiff, not_and, not_not] at ht
        by_cases htT : t ∈ T
        · exact Or.inr (ht htT)
        · exact Or.inl htT
  refine measure_eq_of_map_eval_dense (μ := (ν : Measure (SkorokhodSpace E)))
    (ν := (μ : Measure (SkorokhodSpace E))) hS_dense fun k t htS ↦ ?_
  let π : SkorokhodSpace E → (Fin k → E) := fun x i ↦ x (t i)
  have hπ_m : Measurable π := Measurable.of_eval fun i ↦ measurable_eval_of_separable (t i)
  have hπ_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace E)), ContinuousAt π x :=
    (ae_all_iff.mpr fun i ↦
      (show ∀ᵐ (x : SkorokhodSpace E) ∂(ν : Measure (SkorokhodSpace E)),
        ContinuousAt (x : ℝ≥0 → E) (t i) by simpa [D] using (htS i).2).mono
        fun x hx ↦ continuousAt_eval_of_continuousAt hx).mono
      fun _ hx ↦ continuousAt_pi.mpr hx
  have hlim1 :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt hν hπ_m hπ_cont
  have hlim2 := (hfidi k t fun i ↦ (htS i).1).comp hφ.tendsto_atTop
  have heq := tendsto_nhds_unique hlim1 hlim2
  simpa [ProbabilityMeasure.map, π] using congrArg ProbabilityMeasure.toMeasure heq

/-- **Prokhorov weak convergence on `SkorokhodSpace E`**: for a separable metric Borel space `E`,
if `μs` is tight in `SkorokhodSpace E` and all finite-dimensional distributions of `μs` converge
weakly to those of `μ`, then `μs` converges weakly to `μ`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi
    {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure (SkorokhodSpace E)} {μ : ProbabilityMeasure (SkorokhodSpace E)}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (SkorokhodSpace E))))
    (hfidi : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Tendsto (fun n ↦ (μs n).map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i)))
        atTop (𝓝 (μ.map (fun x : SkorokhodSpace E ↦ fun i ↦ x (t i))))) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi_cocountable hTight
    (by rw [Set.compl_univ]; exact Set.countable_empty) fun k t _ ↦ hfidi k t

/-- **Prokhorov convergence in distribution on `SkorokhodSpace E` (co-countable fidi version)**:
if the laws `(P n).map (W n)` form a tight family in `SkorokhodSpace E` and their
finite-dimensional distributions converge in distribution to those of `Y` on a co-countable set
$T \subseteq \mathbb{R}_{\ge 0}$, then `W n` converges in distribution to `Y` in
`SkorokhodSpace E`. -/
theorem tendstoInDistribution_of_isTightMeasureSet_of_fidi_cocountable
    {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : Ω' → SkorokhodSpace E}
    (hW : ∀ n, AEMeasurable (W n) (P n)) (hY : AEMeasurable Y P')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W n)))
    {T : Set ℝ≥0} (hT_count : Tᶜ.Countable)
    (hfidi : ∀ (k : ℕ) (t : Fin k → ℝ≥0), (∀ i, t i ∈ T) →
      TendstoInDistribution (fun n ω i ↦ W n ω (t i)) atTop (fun ω' i ↦ Y ω' (t i)) P P') :
    TendstoInDistribution W atTop Y P P' where
  forall_aemeasurable := hW
  aemeasurable_limit := hY
  tendsto := by
    have hTight' : IsTightMeasureSet (Set.range fun n ↦
        (((P n).map (W n)).toProbabilityMeasure : Measure (SkorokhodSpace E))) := by
      simpa using hTight
    refine tendsto_probabilityMeasure_of_isTightMeasureSet_of_fidi_cocountable hTight' hT_count
      fun k t ht ↦ ?_
    let π : SkorokhodSpace E → (Fin k → E) := fun x i ↦ x (t i)
    have hπ_m : Measurable π := Measurable.of_eval fun i ↦ measurable_eval_of_separable (t i)
    have hlim := (hfidi k t ht).tendsto
    have hlim_eq : (P'.map Y).toProbabilityMeasure.map π = (P'.map (π ∘ Y)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective <| by
        simpa [ProbabilityMeasure.map] using
          AEMeasurable.map_map_of_aemeasurable hπ_m.aemeasurable hY
    change Tendsto (fun n ↦ ((P n).map (W n)).toProbabilityMeasure.map π) atTop
      (𝓝 ((P'.map Y).toProbabilityMeasure.map π))
    rw [hlim_eq]
    refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    simpa [ProbabilityMeasure.map, Function.comp_def, π] using
      (AEMeasurable.map_map_of_aemeasurable hπ_m.aemeasurable (hW n)).symm

/-- **Prokhorov convergence in distribution on `SkorokhodSpace E`**: if `(P n).map (W n)` is tight
in `SkorokhodSpace E` and all finite-dimensional distributions of `W n` converge in distribution to
those of `Y`, then `W n` converges in distribution to `Y` in `SkorokhodSpace E`. -/
theorem tendstoInDistribution_of_isTightMeasureSet_of_fidi
    {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : Ω' → SkorokhodSpace E}
    (hW : ∀ n, AEMeasurable (W n) (P n)) (hY : AEMeasurable Y P')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W n)))
    (hfidi : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      TendstoInDistribution (fun n ω i ↦ W n ω (t i)) atTop (fun ω' i ↦ Y ω' (t i)) P P') :
    TendstoInDistribution W atTop Y P P' :=
  tendstoInDistribution_of_isTightMeasureSet_of_fidi_cocountable hW hY hTight
    (by rw [Set.compl_univ]; exact Set.countable_empty) fun k t _ ↦ hfidi k t

private def clopenCylSets {E : Type*} [TopologicalSpace E] (𝒞 : Set (Set E)) :
    Set (Set (SkorokhodSpace E)) :=
  {S | ∃ (k : ℕ) (t : Fin (k + 1) → ℝ≥0) (U : Fin (k + 1) → Set E),
    StrictMono t ∧ t 0 = 0 ∧ (∀ i, U i ∈ 𝒞) ∧
      S = {x : SkorokhodSpace E | ∀ i, x (t i) ∈ U i}}

private lemma isPiSystem_clopenCylSets {E : Type*} [TopologicalSpace E]
    {𝒞 : Set (Set E)} (h𝒞_pi : IsPiSystem 𝒞) (h𝒞_univ : Set.univ ∈ 𝒞) :
    IsPiSystem (clopenCylSets 𝒞) := by
  classical
  rintro S₁ ⟨k₁, t₁, U₁, ht₁, ht₁0, hU₁, rfl⟩ S₂ ⟨k₂, t₂, U₂, ht₂, _, hU₂, rfl⟩ hne_inter
  let F : Finset ℝ≥0 := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have h0F : (0 : ℝ≥0) ∈ F := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have hF_pos : 0 < F.card := Finset.Nonempty.card_pos ⟨0, h0F⟩
  let m : ℕ := F.card - 1
  have hm : F.card = m + 1 := (Nat.sub_add_cancel hF_pos).symm
  let e : Fin (m + 1) ≃o F := F.orderIsoOfFin hm
  let t : Fin (m + 1) → ℝ≥0 := fun r ↦ (e r).val
  have ht_mono : StrictMono t := fun _ _ h ↦ e.strictMono h
  have he0 : e 0 ≤ ⟨0, h0F⟩ := by simpa using e.monotone (Fin.zero_le (e.symm ⟨0, h0F⟩))
  have ht0 : t 0 = 0 := le_antisymm (Subtype.coe_le_coe.mpr he0) zero_le
  let A₁ (r : Fin (m + 1)) : Set E :=
    if h : ∃ i : Fin (k₁ + 1), t₁ i = t r then U₁ (Classical.choose h) else Set.univ
  let A₂ (r : Fin (m + 1)) : Set E :=
    if h : ∃ j : Fin (k₂ + 1), t₂ j = t r then U₂ (Classical.choose h) else Set.univ
  let U (r : Fin (m + 1)) : Set E := A₁ r ∩ A₂ r
  have hA₁_mem : ∀ r, A₁ r ∈ 𝒞 := fun r ↦ by
    dsimp only [A₁]; split_ifs; exacts [hU₁ _, h𝒞_univ]
  have hA₂_mem : ∀ r, A₂ r ∈ 𝒞 := fun r ↦ by
    dsimp only [A₂]; split_ifs; exacts [hU₂ _, h𝒞_univ]
  have h_eq : {x : SkorokhodSpace E | ∀ i, x (t₁ i) ∈ U₁ i} ∩
      {x : SkorokhodSpace E | ∀ j, x (t₂ j) ∈ U₂ j} =
      {x : SkorokhodSpace E | ∀ r, x (t r) ∈ U r} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, U]
    constructor
    · rintro ⟨hx₁, hx₂⟩ r
      refine ⟨?_, ?_⟩
      · dsimp only [A₁]; split_ifs with h
        · have heq := Classical.choose_spec h
          convert hx₁ (Classical.choose h) using 2
          exact heq.symm
        · trivial
      · dsimp only [A₂]; split_ifs with h
        · have heq := Classical.choose_spec h
          convert hx₂ (Classical.choose h) using 2
          exact heq.symm
        · trivial
    · intro hx
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · let r : Fin (m + 1) := e.symm ⟨t₁ i, Finset.mem_union_left _
          (Finset.mem_image_of_mem t₁ (Finset.mem_univ i))⟩
        have htr : t r = t₁ i := congrArg Subtype.val (e.apply_symm_apply _)
        have hex : ∃ i', t₁ i' = t r := ⟨i, htr.symm⟩
        have hch : Classical.choose hex = i := ht₁.injective ((Classical.choose_spec hex).trans htr)
        have hmem : x (t r) ∈ A₁ r := (hx r).1
        rw [htr] at hmem
        have hA₁_eq : A₁ r = U₁ i := by simp [A₁, hex, hch]
        rwa [hA₁_eq] at hmem
      · let r : Fin (m + 1) := e.symm ⟨t₂ j, Finset.mem_union_right _
          (Finset.mem_image_of_mem t₂ (Finset.mem_univ j))⟩
        have htr : t r = t₂ j := congrArg Subtype.val (e.apply_symm_apply _)
        have hex : ∃ j', t₂ j' = t r := ⟨j, htr.symm⟩
        have hch : Classical.choose hex = j := ht₂.injective ((Classical.choose_spec hex).trans htr)
        have hmem : x (t r) ∈ A₂ r := (hx r).2
        rw [htr] at hmem
        have hA₂_eq : A₂ r = U₂ j := by simp [A₂, hex, hch]
        rwa [hA₂_eq] at hmem
  rcases hne_inter with ⟨x₀, hx₀⟩
  rw [h_eq] at hx₀
  exact ⟨m, t, U, ht_mono, ht0,
    fun r ↦ h𝒞_pi _ (hA₁_mem r) _ (hA₂_mem r) ⟨x₀ (t r), hx₀ r⟩, h_eq⟩

private lemma generateFrom_clopenCylSets_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {𝒞 : Set (Set E)} (h𝒞_univ : Set.univ ∈ 𝒞)
    (h𝒞_gen : borel E ≤ MeasurableSpace.generateFrom 𝒞)
    (h𝒞_clopen : ∀ U ∈ 𝒞, IsClopen U) :
    MeasurableSpace.generateFrom (clopenCylSets 𝒞) = cylindricalSigmaAlgebra E := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, t, U, _, _, hU, rfl⟩
    rw [show {x : SkorokhodSpace E | ∀ i, x (t i) ∈ U i} =
        ⋂ i : Fin (k + 1), (fun x : SkorokhodSpace E ↦ x (t i)) ⁻¹' U i by ext x; simp]
    exact MeasurableSet.iInter fun i ↦
      measurable_eval_cylindrical (t i) (h𝒞_clopen _ (hU i)).isOpen.measurableSet
  · rw [cylindricalSigmaAlgebra_def]
    refine iSup_le fun t₀ ↦ ?_
    rw [BorelSpace.measurable_eq (α := E)]
    refine (MeasurableSpace.comap_mono h𝒞_gen).trans ?_
    rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, rfl⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t₀) with rfl | ht₀
    · refine MeasurableSpace.measurableSet_generateFrom
        ⟨0, ![0], ![U], fun i j hij ↦ (lt_irrefl _ (Fin.ext (by omega : i.val = j.val) ▸ hij)).elim,
          rfl, fun i ↦ by fin_cases i; exact hU, by ext x; simp⟩
    · refine MeasurableSpace.measurableSet_generateFrom
        ⟨1, ![0, t₀], ![Set.univ, U], Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
            fin_cases j; exact ht₀, rfl, fun i ↦ by fin_cases i; exacts [h𝒞_univ, hU], ?_⟩
      ext x; simp [Fin.forall_fin_two]

private lemma tendsto_measure_clopen_cyl_right {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    {s : ℕ → Fin (k + 1) → ℝ≥0} {U : Fin (k + 1) → Set E}
    (hU_clopen : ∀ i, IsClopen (U i))
    (hs_tend : ∀ i, Tendsto (fun n ↦ s n i) atTop (𝓝[≥] (t i)))
    (ρ : Measure (SkorokhodSpace E)) [IsFiniteMeasure ρ] :
    Tendsto (fun n ↦ ρ {x : SkorokhodSpace E | ∀ i, x (s n i) ∈ U i})
      atTop (𝓝 (ρ {x : SkorokhodSpace E | ∀ i, x (t i) ∈ U i})) := by
  have hmeas_cyl : ∀ r : Fin (k + 1) → ℝ≥0,
      MeasurableSet {x : SkorokhodSpace E | ∀ i, x (r i) ∈ U i} := fun r ↦ by
    rw [show {x : SkorokhodSpace E | ∀ i, x (r i) ∈ U i} =
        ⋂ i : Fin (k + 1), (fun x : SkorokhodSpace E ↦ x (r i)) ⁻¹' U i by ext x; simp]
    exact MeasurableSet.iInter fun i ↦
      measurable_eval_of_separable (r i) (hU_clopen i).isOpen.measurableSet
  let F (n : ℕ) : SkorokhodSpace E → ℝ≥0∞ :=
    {x : SkorokhodSpace E | ∀ i, x (s n i) ∈ U i}.indicator (fun _ ↦ 1)
  let F₀ : SkorokhodSpace E → ℝ≥0∞ :=
    {x : SkorokhodSpace E | ∀ i, x (t i) ∈ U i}.indicator (fun _ ↦ 1)
  have hF_lim : ∀ x : SkorokhodSpace E, Tendsto (fun n ↦ F n x) atTop (𝓝 (F₀ x)) := fun x ↦ by
    have hev : ∀ᶠ n in atTop, (∀ i, x (s n i) ∈ U i) ↔ (∀ i, x (t i) ∈ U i) := by
      have hi : ∀ i : Fin (k + 1), ∀ᶠ n in atTop, x (s n i) ∈ U i ↔ x (t i) ∈ U i := fun i ↦ by
        have hci : ContinuousWithinAt x (Set.Ici (t i)) (t i) :=
          continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous (t i))
        have hx_tend : Tendsto (fun n ↦ x (s n i)) atTop (𝓝 (x (t i))) :=
          hci.tendsto.comp (hs_tend i)
        by_cases hxt : x (t i) ∈ U i
        · filter_upwards [hx_tend.eventually ((hU_clopen i).isOpen.mem_nhds hxt)] with n hn
          exact iff_of_true hn hxt
        · filter_upwards [hx_tend.eventually
              ((hU_clopen i).isClosed.isOpen_compl.mem_nhds hxt)] with n hn
          exact iff_of_false hn hxt
      filter_upwards [eventually_all.mpr hi] with n hn; exact forall_congr' hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    by_cases h : ∀ i, x (t i) ∈ U i
    · have h1 : x ∈ {y : SkorokhodSpace E | ∀ i, y (t i) ∈ U i} := h
      have h2 : x ∈ {y : SkorokhodSpace E | ∀ i, y (s n i) ∈ U i} := hn.mpr h
      simp only [F, F₀, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : x ∉ {y : SkorokhodSpace E | ∀ i, y (t i) ∈ U i} := h
      have h2 : x ∉ {y : SkorokhodSpace E | ∀ i, y (s n i) ∈ U i} := fun hs ↦ h (hn.mp hs)
      simp only [F, F₀, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have h := tendsto_lintegral_of_dominated_convergence (μ := ρ) (fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ measurable_const.indicator (hmeas_cyl (s n)))
    (fun n ↦ Eventually.of_forall fun x ↦ by
      dsimp only [F]; simp only [Set.indicator]; split_ifs <;> simp)
    (by simp) (Eventually.of_forall hF_lim)
  simpa [F, F₀, lintegral_indicator (hmeas_cyl _)] using h

/-- **Prokhorov weak convergence via clopen $\pi$-system cylinders on `SkorokhodSpace E`**:
let `E` be a separable metric Borel space and let `𝒞` be a $\pi$-system of clopen subsets of `E`
containing `Set.univ` and generating `borel E`. If a sequence `μs` of probability measures on
`SkorokhodSpace E` is tight and, for every strictly increasing time grid
$0 = t_0 < t_1 < \dots < t_k$ and every tuple $U_0, \dots, U_k \in \mathcal{C}$, the cylinder
probabilities `(μs n) {x | ∀ i, x (t i) ∈ U i}` converge to `μ {x | ∀ i, x (t i) ∈ U i}`, then
`μs` converges weakly to `μ`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_clopen_piSystem
    {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {𝒞 : Set (Set E)} (h𝒞_pi : IsPiSystem 𝒞) (h𝒞_univ : Set.univ ∈ 𝒞)
    (h𝒞_gen : borel E ≤ MeasurableSpace.generateFrom 𝒞)
    (h𝒞_clopen : ∀ U ∈ 𝒞, IsClopen U)
    {μs : ℕ → ProbabilityMeasure (SkorokhodSpace E)} {μ : ProbabilityMeasure (SkorokhodSpace E)}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (SkorokhodSpace E))))
    (hcyl : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0) (U : Fin (k + 1) → Set E),
      StrictMono t → t 0 = 0 → (∀ i, U i ∈ 𝒞) →
      Tendsto (fun n ↦ (μs n : Measure (SkorokhodSpace E)) {x | ∀ i, x (t i) ∈ U i})
        atTop (𝓝 ((μ : Measure (SkorokhodSpace E)) {x | ∀ i, x (t i) ∈ U i}))) :
    Tendsto μs atTop (𝓝 μ) := by
  let _ : PseudoMetricSpace (SkorokhodSpace E) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace E)
  let _ : PseudoMetricSpace (ProbabilityMeasure (SkorokhodSpace E)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (SkorokhodSpace E))
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight
    fun φ ν hφ hν ↦ ?_
  refine ProbabilityMeasure.toMeasure_injective ?_
  let D : Set ℝ≥0 :=
    {t : ℝ≥0 | ¬ ∀ᵐ (x : SkorokhodSpace E) ∂(ν : Measure (SkorokhodSpace E)),
      ContinuousAt (x : ℝ≥0 → E) t}
  have hT_dense : Dense Dᶜ :=
    dense_of_countable_compl_nnreal (by
      rw [compl_compl]
      exact countable_not_ae_continuousAt_eval (ν : Measure (SkorokhodSpace E)))
  have h0_mem : (0 : ℝ≥0) ∈ Dᶜ := zero_notMem_not_ae_continuousAt_eval _
  have heq_on_T : ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0) (U : Fin (k + 1) → Set E),
      StrictMono t → t 0 = 0 → (∀ i, t i ∈ Dᶜ) → (∀ i, U i ∈ 𝒞) →
      (ν : Measure (SkorokhodSpace E)) {x | ∀ i, x (t i) ∈ U i} =
        (μ : Measure (SkorokhodSpace E)) {x | ∀ i, x (t i) ∈ U i} := by
    intro k t U ht_mono ht0 ht_cont hU
    let π : SkorokhodSpace E → (Fin (k + 1) → E) := fun x i ↦ x (t i)
    let W : Set (Fin (k + 1) → E) := Set.univ.pi U
    have hW_front : frontier W = ∅ := isClopen_iff_frontier_eq_empty.mp
      ⟨isClosed_set_pi fun i _ ↦ (h𝒞_clopen _ (hU i)).isClosed,
       isOpen_set_pi Set.finite_univ fun i _ ↦ (h𝒞_clopen _ (hU i)).isOpen⟩
    have hπ_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace E)), ContinuousAt π x :=
      (ae_all_iff.mpr fun i ↦
        (show ∀ᵐ (x : SkorokhodSpace E) ∂(ν : Measure (SkorokhodSpace E)),
          ContinuousAt (x : ℝ≥0 → E) (t i) by simpa [D] using ht_cont i).mono
          fun x hx ↦ continuousAt_eval_of_continuousAt hx).mono
        fun _ hx ↦ continuousAt_pi.mpr hx
    have hnull_front : (ν : Measure (SkorokhodSpace E)) (frontier (π ⁻¹' W)) = 0 :=
      measure_mono_null (by
        simpa [hW_front] using
          frontier_preimage_subset_preimage_frontier_union_compl_continuousAt (g := π) W)
        (ae_iff.mp hπ_cont)
    have hpre_eq : π ⁻¹' W = {x : SkorokhodSpace E | ∀ i, x (t i) ∈ U i} := by ext x; simp [π, W]
    have hlim_ν := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν hnull_front
    rw [hpre_eq] at hlim_ν
    exact tendsto_nhds_unique hlim_ν ((hcyl k t U ht_mono ht0 hU).comp hφ.tendsto_atTop)
  refine ext_of_generate_finite (clopenCylSets 𝒞)
    (instMeasurableSpace_eq_cylindricalSigmaAlgebra.trans
      (generateFrom_clopenCylSets_eq h𝒞_univ h𝒞_gen h𝒞_clopen).symm)
    (isPiSystem_clopenCylSets h𝒞_pi h𝒞_univ) ?_ (by simp)
  rintro _ ⟨k, t, U, ht_mono, ht0, hU, rfl⟩
  let gap : ℝ≥0 :=
    if hk : k = 0 then 1
    else (Finset.univ.image fun j : Fin k ↦ t j.succ - t j.castSucc).min'
      (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩)
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hk
    · exact zero_lt_one
    · rw [Finset.lt_min'_iff, Finset.forall_mem_image]
      intro j _
      exact tsub_pos_of_lt (ht_mono j.castSucc_lt_succ)
  have hgap_le : ∀ j : Fin k, gap ≤ t j.succ - t j.castSucc := fun j ↦ by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.pos_of_ne_zero (Fin.pos j).ne')
    dsimp only [gap]; simp only [hk, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hex : ∀ (n : ℕ) (i : Fin (k + 1)), ∃ s : ℝ≥0, s ∈ Dᶜ ∧ (i = 0 → s = 0) ∧
      (i ≠ 0 → t i < s ∧ (s : ℝ) < (t i : ℝ) + min (1 / ((n : ℝ) + 1)) ((gap : ℝ) / 2)) :=
    fun n i ↦ by
      by_cases hi0 : i = 0
      · exact ⟨0, h0_mem, fun _ ↦ rfl, fun h ↦ (h hi0).elim⟩
      · let η : ℝ≥0 := min (1 / ((n : ℝ≥0) + 1)) (gap / 2)
        have hη_pos : 0 < η := lt_min (by positivity) (half_pos hgap_pos)
        let b : ℝ≥0 := t i + η
        have hne : (Set.Ioo (t i) b).Nonempty := ⟨t i + η / 2,
          lt_add_of_pos_right _ (half_pos hη_pos), by
            dsimp only [b]; gcongr; exact NNReal.half_lt_self hη_pos.ne'⟩
        rcases hT_dense.inter_open_nonempty (Set.Ioo (t i) b) isOpen_Ioo hne with ⟨s, hsIoo, hsT⟩
        refine ⟨s, hsT, fun h ↦ (hi0 h).elim, fun _ ↦ ⟨hsIoo.1, ?_⟩⟩
        have hsb : (s : ℝ) < (t i : ℝ) + (η : ℝ) := by simpa [b] using NNReal.coe_lt_coe.mpr hsIoo.2
        have hη_coe : (η : ℝ) = min (1 / ((n : ℝ) + 1)) ((gap : ℝ) / 2) := by
          dsimp only [η]; push_cast; rfl
        rwa [hη_coe] at hsb
  choose s hs_mem hs0 hs_pos using hex
  have hs_mono : ∀ n : ℕ, StrictMono (s n) := fun n ↦
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      have hj_succ_ne : j.succ ≠ 0 := Fin.succ_ne_zero j
      by_cases hj0 : j.castSucc = 0
      · rw [hs0 n j.castSucc hj0]; exact zero_le.trans_lt (hs_pos n j.succ hj_succ_ne).1
      · have h1 := (hs_pos n j.castSucc hj0).2
        have h2 := (hs_pos n j.succ hj_succ_ne).1
        have hgap_j : (gap : ℝ) ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) := by
          have := NNReal.coe_le_coe.mpr (hgap_le j)
          rwa [NNReal.coe_sub (ht_mono j.castSucc_lt_succ).le] at this
        have hmin : min (1 / ((n : ℝ) + 1)) ((gap : ℝ) / 2) ≤ (gap : ℝ) / 2 := min_le_right _ _
        have hgap_r : (0 : ℝ) < (gap : ℝ) := NNReal.coe_pos.mpr hgap_pos
        rw [← NNReal.coe_lt_coe]; linarith [NNReal.coe_lt_coe.mpr h2]
  have hs_tend : ∀ i : Fin (k + 1), Tendsto (fun n ↦ s n i) atTop (𝓝[≥] (t i)) := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simp [hs0 _ 0 rfl, ht0]
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ (hs_pos n i hi0).1.le)
      rw [← NNReal.tendsto_coe]
      refine tendsto_sub_nhds_zero_iff.mp
        (squeeze_zero_norm' (a := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ?_
          tendsto_one_div_add_atTop_nhds_zero_nat)
      filter_upwards with n
      have hgt := (hs_pos n i hi0).1
      have hlt := (hs_pos n i hi0).2
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt))]
      linarith [min_le_left (1 / ((n : ℝ) + 1)) ((gap : ℝ) / 2)]
  have hlim_ν := tendsto_measure_clopen_cyl_right (fun i ↦ h𝒞_clopen _ (hU i)) hs_tend
    (ν : Measure (SkorokhodSpace E))
  have hlim_μ := tendsto_measure_clopen_cyl_right (fun i ↦ h𝒞_clopen _ (hU i)) hs_tend
    (μ : Measure (SkorokhodSpace E))
  have hcongr : (fun n ↦ (ν : Measure (SkorokhodSpace E)) {x | ∀ i, x (s n i) ∈ U i}) =
      fun n ↦ (μ : Measure (SkorokhodSpace E)) {x | ∀ i, x (s n i) ∈ U i} :=
    funext fun n ↦ heq_on_T k (s n) U (hs_mono n) (hs0 n 0 rfl) (hs_mem n) hU
  rw [hcongr] at hlim_ν
  exact tendsto_nhds_unique hlim_ν hlim_μ

end ProkhorovConvergence

/-! ### 3. Concrete Non-Vacuity and Separating Witnesses -/

section NonVacuityWitnesses

private lemma fin_sum_succ_sub_castSucc {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private noncomputable def pwLinearHalfLine (k : ℕ) (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin (k + 1),
    (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
      (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc)) +
    max 0 (x - t (Fin.last (k + 1)))

private lemma monotone_pwLinearHalfLine (k : ℕ) {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) : Monotone (pwLinearHalfLine k t s) := fun _ _ hxy ↦
  add_le_add
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl hxy)) _)
      (div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j)))))
    (max_le_max le_rfl (sub_le_sub_right hxy _))

private lemma pwLinearHalfLine_eq_on_Icc {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_le : x ≤ t m.succ) :
    pwLinearHalfLine k t s x =
      s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) := by
  let val : ℝ :=
    s m.castSucc + (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc)
  let F : Fin (k + 2) → ℝ := fun i ↦ if i ≤ m.castSucc then s i else val
  have hterms : ∀ j : Fin (k + 1),
      (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
        (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc) = F j.succ - F j.castSucc := by
    intro j; dsimp only [F]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · have hj_succ : j.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      simp only [hj_succ, (Fin.castSucc_le_succ j).trans hj_succ, ↓reduceIte,
        min_eq_left ((ht.monotone hj_succ).trans hx_ge),
        max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
    · simp only [not_le.mpr j.castSucc_lt_succ, le_rfl, ↓reduceIte, min_eq_right hx_le,
        max_eq_right hx_ge, val]; ring
    · have hx_cs : x ≤ t j.castSucc :=
        hx_le.trans (ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      simp only [not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt),
        not_le.mpr ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ), ↓reduceIte,
        min_eq_right (hx_cs.trans (ht.monotone (Fin.castSucc_le_succ j))),
        max_eq_left hx_cs, sub_self, mul_zero]
  have hx_last : x ≤ t (Fin.last (k + 1)) := hx_le.trans (ht.monotone (Fin.le_last m.succ))
  have htail : max 0 (x - t (Fin.last (k + 1))) = 0 := max_eq_left (sub_nonpos.mpr hx_last)
  dsimp only [pwLinearHalfLine]
  rw [htail, add_zero, Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc F]
  simp [F, hs0, not_le.mpr (Fin.castSucc_lt_last m), val]

private lemma pwLinearHalfLine_eq_of_ge {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) {x : ℝ} (hx : t (Fin.last (k + 1)) ≤ x) :
    pwLinearHalfLine k t s x = s (Fin.last (k + 1)) + (x - t (Fin.last (k + 1))) := by
  have hterms : ∀ j : Fin (k + 1),
      (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
        (max (t j.castSucc) (min (t j.succ) x) - t j.castSucc) = s j.succ - s j.castSucc :=
    fun j ↦ by
      have hle : t j.succ ≤ x := (ht.monotone (Fin.le_last j.succ)).trans hx
      rw [min_eq_left hle, max_eq_right (ht.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ht j.castSucc_lt_succ).ne')]
  dsimp only [pwLinearHalfLine]
  rw [Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc s, hs0, sub_zero,
    max_eq_right (sub_nonneg.mpr hx)]

private lemma pwLinearHalfLine_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs0 : s 0 = 0) (i : Fin (k + 2)) :
    pwLinearHalfLine k t s (t i) = s i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [pwLinearHalfLine_eq_of_ge ht hs0 le_rfl, sub_self, add_zero]
  · rw [pwLinearHalfLine_eq_on_Icc ht hs0 j le_rfl (ht.monotone (Fin.castSucc_le_succ j)),
      sub_self, mul_zero, add_zero]

private lemma pwLinearHalfLine_maps_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht : StrictMono t) (hs : StrictMono s) (hs0 : s 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : t m.castSucc ≤ x) (hx_lt : x < t m.succ) :
    s m.castSucc ≤ pwLinearHalfLine k t s x ∧ pwLinearHalfLine k t s x < s m.succ := by
  refine ⟨by rw [← pwLinearHalfLine_apply_node ht hs0 m.castSucc]
             exact monotone_pwLinearHalfLine k ht hs hx_ge, ?_⟩
  rw [pwLinearHalfLine_eq_on_Icc ht hs0 m hx_ge hx_lt.le]
  have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx_lt (t m.castSucc))
    (div_pos (sub_pos.mpr (hs m.castSucc_lt_succ)) hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private lemma pwLinearHalfLine_left_inv {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s)
    {x : ℝ} (hx0 : 0 ≤ x) : pwLinearHalfLine k s t (pwLinearHalfLine k t s x) = x := by
  rcases lt_or_ge x (t (Fin.last (k + 1))) with hx_lt | hx_ge
  · rcases exists_mem_Ico_of_partition ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    have hm_maps := pwLinearHalfLine_maps_Ico ht hs hs0 m hm_ge hm_lt
    rw [pwLinearHalfLine_eq_on_Icc hs ht0 m hm_maps.1 hm_maps.2.le,
      pwLinearHalfLine_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    have ht_ne : t m.succ - t m.castSucc ≠ 0 := sub_ne_zero.mpr (ht m.castSucc_lt_succ).ne'
    have hs_ne : s m.succ - s m.castSucc ≠ 0 := sub_ne_zero.mpr (hs m.castSucc_lt_succ).ne'
    field_simp [ht_ne, hs_ne]; ring
  · rw [pwLinearHalfLine_eq_of_ge ht hs0 hx_ge, pwLinearHalfLine_eq_of_ge hs ht0 (by linarith)]
    ring

private lemma pwLinearHalfLine_sub_self_abs_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0)
    {ε : ℝ} (h_close : ∀ i : Fin (k + 2), |s i - t i| ≤ ε)
    {x : ℝ} (hx0 : 0 ≤ x) : |pwLinearHalfLine k t s x - x| ≤ ε := by
  rcases lt_or_ge x (t (Fin.last (k + 1))) with hx_lt | hx_ge
  · rcases exists_mem_Ico_of_partition ht0 hx0 hx_lt with ⟨m, hm_ge, hm_lt⟩
    rw [pwLinearHalfLine_eq_on_Icc ht hs0 m hm_ge hm_lt.le]
    let α : ℝ := (x - t m.castSucc) / (t m.succ - t m.castSucc)
    have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm_ge) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm_lt.le _)
    have hid : s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (x - t m.castSucc) - x =
        (1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ) := by
      dsimp only [α]; have hne := hden.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ)|
      _ ≤ (1 - α) * |s m.castSucc - t m.castSucc| + α * |s m.succ - t m.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
        (mul_le_mul_of_nonneg_left (h_close m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (h_close m.succ) hα0)
      _ = ε := by ring
  · rw [pwLinearHalfLine_eq_of_ge ht hs0 hx_ge]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h_close (Fin.last (k + 1))

private noncomputable def pwLinearTimeChange {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) : TimeChange := by
  have hnn : ∀ {a b : Fin (k + 2) → ℝ}, a 0 = 0 → StrictMono a → b 0 = 0 → StrictMono b →
      ∀ x : ℝ≥0, 0 ≤ pwLinearHalfLine k a b x := fun {a b} ha0 ha hb0 hb x ↦ by
    have h0 : pwLinearHalfLine k a b 0 = 0 := by
      simpa [ha0, hb0] using pwLinearHalfLine_apply_node ha hb0 0
    exact h0.symm.trans_le (monotone_pwLinearHalfLine k ha hb (NNReal.coe_nonneg x))
  exact
    { toFun := fun x ↦ ⟨pwLinearHalfLine k t s x, hnn ht0 ht hs0 hs x⟩
      invFun := fun y ↦ ⟨pwLinearHalfLine k s t y, hnn hs0 hs ht0 ht y⟩
      left_inv := fun x ↦
        NNReal.coe_injective (pwLinearHalfLine_left_inv ht0 ht hs0 hs x.val_nonneg)
      right_inv := fun y ↦
        NNReal.coe_injective (pwLinearHalfLine_left_inv hs0 hs ht0 ht y.val_nonneg)
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
          have h1 : pwLinearHalfLine k s t (pwLinearHalfLine k t s x) ≤
              pwLinearHalfLine k s t (pwLinearHalfLine k t s y) :=
            monotone_pwLinearHalfLine k hs ht (NNReal.coe_le_coe.mpr h)
          rw [pwLinearHalfLine_left_inv ht0 ht hs0 hs (NNReal.coe_nonneg x),
            pwLinearHalfLine_left_inv ht0 ht hs0 hs (NNReal.coe_nonneg y)] at h1
          exact NNReal.coe_le_coe.mp h1,
        fun h ↦ NNReal.coe_le_coe.mp
          (monotone_pwLinearHalfLine k ht hs (NNReal.coe_le_coe.mpr h))⟩ }

/-- Concrete non-vacuity and separation witness on `SkorokhodSpace (ℝ × ℝ)`: there exist two
distinct discontinuous jump paths in `SkorokhodSpace (ℝ × ℝ)` that are continuous at `0` and have
distinct Dirac probability laws. -/
theorem exists_distinct_jump_paths_prod_real :
    ∃ x y : SkorokhodSpace (ℝ × ℝ),
      x ≠ y ∧ ¬ Continuous x ∧ ContinuousAt x 0 ∧ ContinuousAt y 0 ∧
      Measure.dirac x ≠ Measure.dirac y := by
  let x : SkorokhodSpace (ℝ × ℝ) :=
    ⟨fun t ↦ (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, 0),
      isCadlag_indicator_Ici_one.continuous_comp₂ IsCadlag.const continuous_id⟩
  let y : SkorokhodSpace (ℝ × ℝ) :=
    ⟨fun t ↦ (0, if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0),
      IsCadlag.const.continuous_comp₂ isCadlag_indicator_Ici_one continuous_id⟩
  have hxy : x ≠ y := fun h ↦ by
    have h1 := congrArg (fun z : SkorokhodSpace (ℝ × ℝ) ↦ (z 1).1) h
    simp [x, y] at h1
  refine ⟨x, y, hxy, fun hc ↦ ?_, continuousAt_zero x, continuousAt_zero y, fun hdir ↦ ?_⟩
  · have h1 : Continuous (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) :=
      continuous_fst.comp hc
    let seq : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 - 1 / ((n : ℝ) + 2))
    have hlt : ∀ n, seq n < 1 := fun n ↦ by
      rw [show seq n = Real.toNNReal (1 - 1 / ((n : ℝ) + 2)) from rfl,
        ← Real.toNNReal_one, Real.toNNReal_lt_toNNReal_iff zero_lt_one]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
          (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by ext n; simp; ring
      rw [heq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hseq : Tendsto seq atTop (𝓝 (1 : ℝ≥0)) := by
      simpa [seq, Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp
        (show Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) by
          simpa using tendsto_const_nhds.sub h0)
    have hlim := (h1.continuousAt (x := 1)).tendsto.comp hseq
    have hval : (fun n ↦ if (1 : ℝ≥0) ≤ seq n then (1 : ℝ) else 0) = fun _ ↦ 0 :=
      funext fun n ↦ by simp [not_le.mpr (hlt n)]
    simp only [Function.comp_def, hval, le_refl, ↓reduceIte] at hlim
    exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)
  · have h1 := congrArg (fun m : Measure (SkorokhodSpace (ℝ × ℝ)) ↦ m {x}) hdir
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hxy.symm] at h1

/-- Concrete non-vacuity witness for
`tendsto_probabilityMeasure_of_isTightMeasureSet_of_clopen_piSystem` on the discrete metric state
space `ℤ`: a non-constant sequence of shifted integer jump paths converges in `SkorokhodSpace ℤ`,
and the Dirac laws of its paths satisfy every hypothesis of the clopen $\pi$-system Prokhorov
theorem and converge weakly to the limiting Dirac law. -/
theorem exists_tendsto_dirac_skorokhod_int_of_clopen_piSystem :
    ∃ (μs : ℕ → ProbabilityMeasure (SkorokhodSpace ℤ)) (μ : ProbabilityMeasure (SkorokhodSpace ℤ)),
      (∀ n, μs n ≠ μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (SkorokhodSpace ℤ))) ∧
      Tendsto μs atTop (𝓝 μ) := by
  let p : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 - 1 / ((n : ℝ) + 2))
  have hp_pos_r : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hp_coe : ∀ n : ℕ, (p n : ℝ) = 1 - 1 / ((n : ℝ) + 2) := fun n ↦
    Real.coe_toNNReal _ (hp_pos_r n).le
  have hp_pos : ∀ n : ℕ, (0 : ℝ≥0) < p n := fun n ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, hp_coe]; exact hp_pos_r n
  have hp_lt : ∀ n : ℕ, p n < 1 := fun n ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hp_coe]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hcad : ∀ c : ℝ≥0, 0 < c → IsCadlag (fun t : ℝ≥0 ↦ if c ≤ t then (1 : ℤ) else 0) :=
    fun c hc ↦ by
      have hc' : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
      have heq : (fun t : ℝ≥0 ↦ if c ≤ t then (1 : ℤ) else 0) =
          fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then (1 : ℤ) else 0)
            ⌊(1 / (c : ℝ)) * (t : ℝ)⌋₊ := by
        ext t
        simp only [Nat.one_le_floor_iff, one_div]
        simp [show (c ≤ t ↔ 1 ≤ (c : ℝ)⁻¹ * (t : ℝ)) by
          rw [← NNReal.coe_le_coe, inv_mul_eq_div, one_le_div hc']]
      rw [heq]
      exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then (1 : ℤ) else 0) (by positivity)
  let x : SkorokhodSpace ℤ := ⟨fun t ↦ if (1 : ℝ≥0) ≤ t then 1 else 0, hcad 1 zero_lt_one⟩
  let u : ℕ → SkorokhodSpace ℤ := fun n ↦ ⟨fun t ↦ if p n ≤ t then 1 else 0, hcad (p n) (hp_pos n)⟩
  have hu_tend : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_forall_skorokhodCostAt]
    intro T ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    let q : Fin 3 → ℝ := ![0, (p n : ℝ), 2]
    let s : Fin 3 → ℝ := ![0, 1, 2]
    have hq_mono : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      fin_cases j
      · exact NNReal.coe_pos.mpr (hp_pos n)
      · have hp1 : (p n : ℝ) < 1 := NNReal.coe_lt_coe.mpr (hp_lt n)
        change (p n : ℝ) < 2; linarith
    have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      fin_cases j <;> norm_num [s]
    let γ : TimeChange := pwLinearTimeChange rfl hq_mono rfl hs_mono
    have hγ_apply : ∀ t : ℝ≥0, (γ t : ℝ) = pwLinearHalfLine 1 q s (t : ℝ) := fun _ ↦ rfl
    have hpn_sub : |(1 : ℝ) - (p n : ℝ)| = 1 / ((n : ℝ) + 2) := by
      rw [hp_coe n, show (1 : ℝ) - (1 - 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) by ring,
        abs_of_pos (by positivity)]
    have hbound : 1 / ((n : ℝ) + 2) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])).trans_lt hN
    refine ⟨γ, (skorokhodCostAt_le_iff.mpr ⟨timeDistortion_le fun t _ ↦ ?_,
      distSupAt_le fun t _ ↦ ?_⟩).trans_lt hbound⟩
    · rw [hγ_apply]
      exact pwLinearHalfLine_sub_self_abs_le rfl hq_mono rfl (fun i ↦ by
        fin_cases i
        · have h0 : |s ⟨0, by decide⟩ - q ⟨0, by decide⟩| = 0 := by simp [q, s]
          rw [h0]; exact (abs_nonneg (1 - (p n : ℝ))).trans hpn_sub.le
        · dsimp only [q, s]; exact hpn_sub.le
        · have h2 : |s ⟨2, by decide⟩ - q ⟨2, by decide⟩| = 0 := by simp [q, s]
          rw [h2]; exact (abs_nonneg (1 - (p n : ℝ))).trans hpn_sub.le) t.val_nonneg
    · have hγp : γ (p n) = 1 := NNReal.coe_injective <| by
        rw [hγ_apply]
        have hnode := pwLinearHalfLine_apply_node (t := q) (s := s) hq_mono rfl (1 : Fin 3)
        simpa [q, s] using hnode
      have hiff : (1 : ℝ≥0) ≤ γ t ↔ p n ≤ t := by rw [← hγp, γ.le_iff_le]
      have hval : x (γ t) = u n t := by
        dsimp only [x, u, coe_mk]
        by_cases h : p n ≤ t <;> simp [h, hiff]
      rw [hval, dist_self]; positivity
  let μs : ℕ → ProbabilityMeasure (SkorokhodSpace ℤ) :=
    fun n ↦ (Measure.dirac (u n)).toProbabilityMeasure
  let μ : ProbabilityMeasure (SkorokhodSpace ℤ) := (Measure.dirac x).toProbabilityMeasure
  have hne : ∀ n, μs n ≠ μ := fun n h ↦ by
    have hmeas := congrArg ProbabilityMeasure.toMeasure h
    simp only [μs, μ, Measure.coe_toProbabilityMeasure] at hmeas
    have hsing := congrArg (fun m : Measure (SkorokhodSpace ℤ) ↦ m {x}) hmeas
    have hux : u n ≠ x := fun heq ↦ by
      have h1 := congrArg (fun z : SkorokhodSpace ℤ ↦ z (p n)) heq
      simp [u, x, not_le.mpr (hp_lt n)] at h1
    simp [Measure.dirac_apply' _ (measurableSet_singleton x), hux] at hsing
  have hK_comp : IsCompact (insert x (Set.range u)) := hu_tend.isCompact_insert_range
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (SkorokhodSpace ℤ))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro _ _
    refine ⟨insert x (Set.range u), hK_comp, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hmem : u n ∈ insert x (Set.range u) := Or.inr ⟨n, rfl⟩
    simp [μs, Measure.dirac_apply' _ hK_comp.isClosed.isOpen_compl.measurableSet, hmem]
  have hlim : Tendsto μs atTop (𝓝 μ) := by
    refine tendsto_probabilityMeasure_of_isTightMeasureSet_of_clopen_piSystem
      (𝒞 := Set.univ) (fun _ _ _ _ _ ↦ trivial) trivial
      (fun S _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_univ S))
      (fun U _ ↦ ⟨isClosed_discrete U, isOpen_discrete U⟩) hTight ?_
    intro k t U _ _ _
    let E_set : Set (SkorokhodSpace ℤ) := {z | ∀ i, z (t i) ∈ U i}
    have hE_meas : MeasurableSet E_set := by
      rw [show E_set = ⋂ i : Fin (k + 1), (fun z : SkorokhodSpace ℤ ↦ z (t i)) ⁻¹' U i by
        ext z; simp [E_set]]
      exact MeasurableSet.iInter fun i ↦
        measurable_eval_of_separable (t i) (isOpen_discrete (U i)).measurableSet
    have hev : ∀ᶠ n in atTop, u n ∈ E_set ↔ x ∈ E_set := by
      have hi : ∀ i : Fin (k + 1), ∀ᶠ n in atTop, u n (t i) = x (t i) := fun i ↦ by
        rcases lt_or_ge (t i) 1 with hlt | hge
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))
          filter_upwards [eventually_ge_atTop N] with n hn
          have hlt_pn : t i < p n := by
            rw [← NNReal.coe_lt_coe, hp_coe n]
            have hle : 1 / ((n : ℝ) + 2) < 1 - (t i : ℝ) :=
              (one_div_le_one_div_of_le (by positivity)
                (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])).trans_lt hN
            linarith
          simp [u, x, not_le.mpr hlt, not_le.mpr hlt_pn]
        · exact Eventually.of_forall fun n ↦ by
            simp [u, x, hge, (hp_lt n).le.trans hge]
      filter_upwards [eventually_all.mpr hi] with n hn
      exact forall_congr' fun i ↦ by rw [hn i]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    change (Measure.dirac x) E_set = (Measure.dirac (u n)) E_set
    rw [Measure.dirac_apply' x hE_meas, Measure.dirac_apply' (u n) hE_meas]
    by_cases hx : x ∈ E_set
    · simp [hx, hn.mpr hx]
    · simp [hx, mt hn.mp hx]
  exact ⟨μs, μ, hne, hTight, hlim⟩

end NonVacuityWitnesses

end ProbabilityTheory.SkorokhodSpace
