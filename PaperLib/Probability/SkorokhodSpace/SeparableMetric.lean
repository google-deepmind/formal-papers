module

public import PaperLib.Probability.SkorokhodSpace.HalfLine

import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.Data.NNRat.Encodable
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Metrizability, Separability, and Cylindrical $\sigma$-Algebra of `SkorokhodSpace E`

This module develops the foundational topological and Borel-measurability properties of the
half-line Skorokhod space `ProbabilityTheory.SkorokhodSpace E` ($D([0, \infty), E)$) for separable
metric and pseudometric state spaces $E$:

1. **Hausdorff separation and metrizability**: for any metric space `E`, `SkorokhodSpace E` is
   $T_0$ (hence $T_2$) and metrizable under its Skorokhod $J_1$ uniformity.
2. **Separability and second-countability**: for any separable pseudometric space `E`, rational
   piecewise-constant càdlàg step paths with values in a countable dense subset of `E` form a
   countable dense subset of `SkorokhodSpace E`, making `SkorokhodSpace E` separable and
   second-countable.
3. **Borel and cylindrical $\sigma$-algebras**: for any separable pseudometric Borel space `E`,
   every coordinate evaluation $x \mapsto x(t)$ is Borel measurable and the Borel $\sigma$-algebra
   on `SkorokhodSpace E` coincides with `cylindricalSigmaAlgebra E`.

## Main declarations

- **Separation and metrizability**: `SkorokhodSpace.instT0Space`,
  `SkorokhodSpace.instMetrizableSpace`.
- **Separability and second-countability**: `SkorokhodSpace.instSeparableSpace`,
  `SkorokhodSpace.instSecondCountableTopologyOfSeparable`.
- **Cylindrical $\sigma$-algebra and Borel coincidence**: `SkorokhodSpace.cylindricalSigmaAlgebra`,
  `SkorokhodSpace.cylindricalSigmaAlgebra_def`, `SkorokhodSpace.measurable_eval_of_separable`,
  `SkorokhodSpace.borel_eq_cylindricalSigmaAlgebra`,
  `SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra`.

## References

* Tyler Pierce, David Weisbart, *Brownian Motion in the $p$-Adic Integers is a Limit of Discrete
  Time Random Walks*, arXiv:2407.05561 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace ProbabilityTheory.SkorokhodSpace

/-! ### 1. Separation ($T_0$) and Metrizability of `SkorokhodSpace E` -/

section SeparationAndMetrizability

/-- For any metric space `E`, the Skorokhod $J_1$ space `SkorokhodSpace E` is $T_0$ (and hence
Hausdorff, since it carries a uniform structure). -/
instance instT0Space {E : Type*} [MetricSpace E] : T0Space (SkorokhodSpace E) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  ext t
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  have hmem : (x, y) ∈ (𝓤 (SkorokhodSpace E)).ker := inseparable_iff_ker_uniformity.mp hxy
  have hcost : ∀ n : ℕ, ∃ γ : TimeChange,
      skorokhodCostAt x y (t + 1) γ < 1 / (2 * ((n : ℝ) + 1)) := fun n ↦
    Filter.mem_ker.mp hmem _ (uniformity_hasBasis.mem_of_mem
      (i := (t + 1, 1 / (2 * ((n : ℝ) + 1)))) (by positivity))
  choose γ hγ using hcost
  let s : ℕ → ℝ≥0 := fun n ↦ t + 1 / ((n : ℝ≥0) + 1)
  have hs_gt : ∀ n : ℕ, t < s n := fun n ↦ lt_add_of_pos_right t (by positivity)
  have hs_le : ∀ n : ℕ, s n ≤ t + 1 := fun n ↦ add_le_add_right
    (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le) zero_le) t
  have hs_tend : Tendsto s atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      rw [← NNReal.tendsto_coe]
      simpa [s] using (tendsto_const_nhds (x := (t : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall hs_gt)
  have hγs_gt : ∀ n : ℕ, t < γ n (s n) := fun n ↦ by
    have htd : |(γ n (s n) : ℝ) - (s n : ℝ)| < 1 / (2 * ((n : ℝ) + 1)) :=
      ((abs_coe_sub_le_timeDistortion (γ n) (hs_le n)).trans
        (timeDistortion_le_skorokhodCostAt x y (t + 1) (γ n))).trans_lt (hγ n)
    have hsn : (s n : ℝ) = (t : ℝ) + 1 / ((n : ℝ) + 1) := by simp [s]
    have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← NNReal.coe_lt_coe]; linarith [(abs_lt.mp htd).1]
  have hγs_tend : Tendsto (fun n ↦ γ n (s n)) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hγs_gt)
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (g := fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) (fun _ ↦ dist_nonneg)
        (fun n ↦ ?_)
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ))
    have htd : |(γ n (s n) : ℝ) - (s n : ℝ)| < 1 / (2 * ((n : ℝ) + 1)) :=
      ((abs_coe_sub_le_timeDistortion (γ n) (hs_le n)).trans
        (timeDistortion_le_skorokhodCostAt x y (t + 1) (γ n))).trans_lt (hγ n)
    have hsn : (s n : ℝ) = (t : ℝ) + 1 / ((n : ℝ) + 1) := by simp [s]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hγs_gt n)))]
    have h2 := (abs_lt.mp htd).2
    have hcalc : 1 / ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1)) =
        (3 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
      rw [← one_div_mul_one_div (2 : ℝ) ((n : ℝ) + 1)]; ring
    linarith
  have hdist_tend :
      Tendsto (fun n ↦ dist (x (γ n (s n))) (y (s n))) atTop (𝓝 (dist (x t) (y t))) :=
    ((x.isRightContinuous t).tendsto.comp hγs_tend).dist
      ((y.isRightContinuous t).tendsto.comp hs_tend)
  have hdist_zero : Tendsto (fun n ↦ dist (x (γ n (s n))) (y (s n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (((dist_le_distSupAt x y (γ n) (hs_le n)).trans
        (distSupAt_le_skorokhodCostAt x y (t + 1) (γ n))).trans (hγ n).le).trans_eq
        (one_div_mul_one_div (2 : ℝ) ((n : ℝ) + 1)).symm)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ))
  exact (tendsto_nhds_unique hdist_tend hdist_zero).le

/-- For any metric space `E`, the Skorokhod $J_1$ space `SkorokhodSpace E` is metrizable. -/
instance instMetrizableSpace {E : Type*} [MetricSpace E] : MetrizableSpace (SkorokhodSpace E) :=
  UniformSpace.metrizableSpace

end SeparationAndMetrizability

/-! ### 2. Oscillation Partitions, Rational Step Paths, Separability, and Second-Countability -/

section Separability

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

private lemma exists_rat_approx_nnreal_partition {k : ℕ} {t : Fin (k + 2) → ℝ≥0}
    (ht0 : t 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin (k + 2) → ℚ≥0, q 0 = 0 ∧ ∀ i : Fin (k + 2), |(q i : ℝ) - (t i : ℝ)| < δ := by
  have hex : ∀ i : Fin (k + 2), ∃ qi : ℚ≥0,
      |(qi : ℝ) - (t i : ℝ)| < δ ∧ (i = 0 → qi = 0) := fun i ↦ by
    by_cases h0 : i = 0
    · exact ⟨0, by simp [h0, ht0, hδ], fun _ ↦ rfl⟩
    · rcases exists_rat_btwn (lt_add_of_pos_right (t i : ℝ) hδ) with ⟨qi, hq1, hq2⟩
      have hqi_nn : (0 : ℚ) ≤ qi := by exact_mod_cast (NNReal.coe_nonneg (t i)).trans hq1.le
      refine ⟨⟨qi, hqi_nn⟩, ?_, fun h ↦ (h0 h).elim⟩
      change |(qi : ℝ) - (t i : ℝ)| < δ
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  choose q hq_close hq0 using hex
  exact ⟨q, hq0 0 rfl, hq_close⟩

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
      left_inv := fun x ↦ NNReal.coe_injective
        (pwLinearHalfLine_left_inv ht0 ht hs0 hs x.val_nonneg)
      right_inv := fun y ↦ NNReal.coe_injective
        (pwLinearHalfLine_left_inv hs0 hs ht0 ht y.val_nonneg)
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

private noncomputable def stepPathFun {E : Type*} {k : ℕ}
    (q : Fin (k + 2) → ℝ≥0) (v : Fin (k + 2) → E) (t : ℝ≥0) : E :=
  if h : ∃ i : Fin (k + 2), q i ≤ t then
    v ((Finset.univ.filter fun i : Fin (k + 2) ↦ q i ≤ t).max'
      (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩))
  else v 0

private lemma stepPathFun_eq_of_mem_Ico {E : Type*} {k : ℕ}
    {q : Fin (k + 2) → ℝ≥0} (hq : StrictMono q) (v : Fin (k + 2) → E)
    (j : Fin (k + 1)) {t : ℝ≥0} (ht1 : q j.castSucc ≤ t) (ht2 : t < q j.succ) :
    stepPathFun q v t = v j.castSucc := by
  have hex : ∃ i : Fin (k + 2), q i ≤ t := ⟨j.castSucc, ht1⟩
  simp only [stepPathFun, hex, ↓reduceDIte]
  congr 1
  refine le_antisymm ?_
    (Finset.le_max' _ j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩))
  refine Finset.max'_le _ _ _ fun i hi ↦ ?_
  have hi_le : q i ≤ t := (Finset.mem_filter.mp hi).2
  by_contra! hgt
  have hj_le : j.succ ≤ i := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
  exact not_lt_of_ge ((hq.monotone hj_le).trans hi_le) ht2

private lemma stepPathFun_eq_of_ge {E : Type*} {k : ℕ}
    {q : Fin (k + 2) → ℝ≥0} (v : Fin (k + 2) → E)
    {t : ℝ≥0} (ht : q (Fin.last (k + 1)) ≤ t) :
    stepPathFun q v t = v (Fin.last (k + 1)) := by
  have hex : ∃ i : Fin (k + 2), q i ≤ t := ⟨Fin.last (k + 1), ht⟩
  simp only [stepPathFun, hex, ↓reduceDIte]
  congr 1
  exact le_antisymm (Fin.le_last _)
    (Finset.le_max' _ (Fin.last (k + 1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))

private lemma isCadlag_stepPathFun {E : Type*} [TopologicalSpace E] {k : ℕ}
    {q : Fin (k + 2) → ℝ≥0} (hq0 : q 0 = 0) (hq : StrictMono q) (v : Fin (k + 2) → E) :
    IsCadlag (stepPathFun q v) where
  isRightContinuous t := by
    rcases lt_or_ge t (q (Fin.last (k + 1))) with ht_lt | ht_ge
    · rcases exists_mem_Ico_of_partition (t := fun i ↦ (q i : ℝ))
          (by simp [hq0]) (NNReal.coe_nonneg t) (NNReal.coe_lt_coe.mpr ht_lt) with ⟨j, hj1, hj2⟩
      have hval : stepPathFun q v t = v j.castSucc :=
        stepPathFun_eq_of_mem_Ico hq v j (NNReal.coe_le_coe.mp hj1) (NNReal.coe_lt_coe.mp hj2)
      change Tendsto (stepPathFun q v) (𝓝[>] t) (𝓝 (stepPathFun q v t))
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (NNReal.coe_lt_coe.mp hj2)] with s hs
      exact (stepPathFun_eq_of_mem_Ico hq v j ((NNReal.coe_le_coe.mp hj1).trans hs.1.le) hs.2).symm
    · change Tendsto (stepPathFun q v) (𝓝[>] t) (𝓝 (stepPathFun q v t))
      rw [stepPathFun_eq_of_ge v ht_ge]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      exact (stepPathFun_eq_of_ge v (ht_ge.trans hs.le)).symm
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · refine ⟨v 0, ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot
    · rcases lt_or_ge (q (Fin.last (k + 1))) t with ht_gt | ht_le
      · refine ⟨v (Fin.last (k + 1)), tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT ht_gt] with s hs
        exact (stepPathFun_eq_of_ge v hs.1.le).symm
      · classical
        let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ q i < t
        have h0S : (0 : Fin (k + 2)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hq0]⟩
        let m : Fin (k + 2) := S.max' ⟨0, h0S⟩
        have hm_lt : q m < t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
        have hm_ne_last : m < Fin.last (k + 1) := by
          by_contra! hge
          rw [le_antisymm (Fin.le_last m) hge] at hm_lt
          exact not_lt_of_ge ht_le hm_lt
        let j : Fin (k + 1) := ⟨m.val, hm_ne_last⟩
        have hj_cast : j.castSucc = m := Fin.ext rfl
        have ht_le_succ : t ≤ q j.succ := by
          by_contra! hlt
          have hle_max : j.succ ≤ m :=
            Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact not_lt_of_ge hle_max (hj_cast ▸ j.castSucc_lt_succ)
        refine ⟨v j.castSucc, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (hj_cast ▸ hm_lt)] with s hs
        exact (stepPathFun_eq_of_mem_Ico hq v j hs.1.le (hs.2.trans_le ht_le_succ)).symm

private noncomputable def ratStepPath {E : Type*} [TopologicalSpace E] (d : ℕ → E)
    (k : ℕ) (q : Fin (k + 2) → ℚ≥0) (v : Fin (k + 2) → ℕ) : SkorokhodSpace E :=
  @dite _ (q 0 = 0 ∧ StrictMono q) (Classical.propDecidable _)
    (fun h ↦ ⟨stepPathFun (fun i ↦ (q i : ℝ≥0)) (fun i ↦ d (v i)),
      isCadlag_stepPathFun (by simp [h.1]) (fun _ _ hab ↦ NNReal.coe_lt_coe.mp (by
        simpa using Rat.cast_lt (K := ℝ).mpr (NNRat.coe_lt_coe.mpr (h.2 hab)))) _⟩)
    (fun _ ↦ const (d 0))

private lemma ratStepPath_apply_of_mem_Ico {E : Type*} [TopologicalSpace E] (d : ℕ → E)
    {k : ℕ} {q : Fin (k + 2) → ℚ≥0} (hq0 : q 0 = 0) (hq : StrictMono q)
    (v : Fin (k + 2) → ℕ) (j : Fin (k + 1)) {t : ℝ≥0}
    (ht1 : (q j.castSucc : ℝ≥0) ≤ t) (ht2 : t < (q j.succ : ℝ≥0)) :
    ratStepPath d k q v t = d (v j.castSucc) := by
  have h : q 0 = 0 ∧ StrictMono q := ⟨hq0, hq⟩
  have heq : ratStepPath d k q v t = stepPathFun (fun i ↦ (q i : ℝ≥0)) (fun i ↦ d (v i)) t := by
    simp [ratStepPath, h]
  rw [heq]
  exact stepPathFun_eq_of_mem_Ico (fun _ _ hab ↦ NNReal.coe_lt_coe.mp (by
    simpa using Rat.cast_lt (K := ℝ).mpr (NNRat.coe_lt_coe.mpr (hq hab)))) _ j ht1 ht2

private lemma exists_ratStepPath_close {E : Type*} [PseudoMetricSpace E]
    {d : ℕ → E} (hd : DenseRange d) (x : SkorokhodSpace E) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0) (q : Fin (k + 2) → ℚ≥0) (v : Fin (k + 2) → ℕ),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = T + 1 ∧ StrictMono t ∧
      q 0 = 0 ∧ StrictMono q ∧
      (∀ (j : Fin (k + 1)) (u w : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ w → w < t j.succ →
          dist (x u) (x w) < ε / 4) ∧
      (∀ i : Fin (k + 2), |((q i : ℚ≥0) : ℝ) - (t i : ℝ)| < min (ε / 2) (1 / 2)) ∧
      (∀ i : Fin (k + 2), dist (x (t i)) (d (v i)) < ε / 4) ∧
      ∃ γ : TimeChange, skorokhodCostAt x (ratStepPath d k q v) T γ < ε := by
  rcases exists_osc_partition_Iic x (show (0 : ℝ≥0) < T + 1 by positivity)
      (show 0 < ε / 4 by linarith) with ⟨k, t, ht0, ht_last, ht_mono, ht_osc⟩
  let gap : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono j.castSucc_lt_succ))
  let δ : ℝ := min (min (ε / 2) (1 / 2)) (gap / 3)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hε) (by norm_num)) (by linarith)
  rcases exists_rat_approx_nnreal_partition ht0 hδ with ⟨q, hq0, hq_close⟩
  have hq_mono : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hgap_j : gap ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
      Finset.inf'_le (fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)) (Finset.mem_univ j)
    have hδ_le : δ ≤ gap / 3 := min_le_right _ _
    have h1 := (abs_lt.mp (hq_close j.castSucc)).2
    have h2 := (abs_lt.mp (hq_close j.succ)).1
    exact NNRat.coe_lt_coe.mp (Rat.cast_lt (K := ℝ).mp (by
      change ((q j.castSucc : ℚ≥0) : ℝ) < ((q j.succ : ℚ≥0) : ℝ); linarith))
  have hv_ex : ∀ i : Fin (k + 2), ∃ vi : ℕ, dist (x (t i)) (d vi) < ε / 4 := fun i ↦ by
    rcases Metric.denseRange_iff.mp hd (x (t i)) (ε / 4) (by linarith) with ⟨vi, hvi⟩
    exact ⟨vi, hvi⟩
  choose v hv_close using hv_ex
  have hq0_r : ((q 0 : ℚ≥0) : ℝ) = 0 := by simp [hq0]
  have ht0_r : (t 0 : ℝ) = 0 := by simp [ht0]
  have hq_mono_r : StrictMono (fun i ↦ ((q i : ℚ≥0) : ℝ)) := fun _ _ hab ↦ by
    simpa using Rat.cast_lt (K := ℝ).mpr (NNRat.coe_lt_coe.mpr (hq_mono hab))
  have ht_mono_r : StrictMono (fun i ↦ (t i : ℝ)) := fun _ _ hab ↦
    NNReal.coe_lt_coe.mpr (ht_mono hab)
  let γ : TimeChange := pwLinearTimeChange hq0_r hq_mono_r ht0_r ht_mono_r
  have hγ_apply : ∀ s : ℝ≥0,
      (γ s : ℝ) = pwLinearHalfLine k (fun i ↦ ((q i : ℚ≥0) : ℝ)) (fun i ↦ (t i : ℝ)) (s : ℝ) :=
    fun _ ↦ rfl
  have hδ_min : δ ≤ min (ε / 2) (1 / 2) := min_le_left _ _
  have hδ_half : δ ≤ ε / 2 := hδ_min.trans (min_le_left _ _)
  have hT_lt_q : (T : ℝ) < ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ) := by
    have h1 := (abs_lt.mp (hq_close (Fin.last (k + 1)))).1
    have hδ1 : δ ≤ 1 / 2 := hδ_min.trans (min_le_right _ _)
    have htl : (t (Fin.last (k + 1)) : ℝ) = (T : ℝ) + 1 := by simp [ht_last]
    linarith
  refine ⟨k, t, q, v, ht0, ht_last, ht_mono, hq0, hq_mono, ht_osc,
    fun i ↦ (hq_close i).trans_le hδ_min, hv_close, γ, ?_⟩
  refine (skorokhodCostAt_le_iff.mpr ⟨timeDistortion_le fun s _ ↦ ?_,
    distSupAt_le fun s hs ↦ ?_⟩).trans_lt (half_lt_self hε)
  · rw [hγ_apply]
    exact pwLinearHalfLine_sub_self_abs_le hq0_r hq_mono_r ht0_r
      (fun i ↦ by rw [abs_sub_comm]; exact (hq_close i).le.trans hδ_half) s.val_nonneg
  · have hs_lt : (s : ℝ) < ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ) :=
      (NNReal.coe_le_coe.mpr hs).trans_lt hT_lt_q
    rcases exists_mem_Ico_of_partition (t := fun i ↦ ((q i : ℚ≥0) : ℝ))
        hq0_r s.val_nonneg hs_lt with
      ⟨j, hj1, hj2⟩
    have hmaps := pwLinearHalfLine_maps_Ico hq_mono_r ht_mono_r ht0_r j hj1 hj2
    have hj1' : (q j.castSucc : ℝ≥0) ≤ s := NNReal.coe_le_coe.mp (by exact_mod_cast hj1)
    have hj2' : s < (q j.succ : ℝ≥0) := NNReal.coe_lt_coe.mp (by exact_mod_cast hj2)
    rw [ratStepPath_apply_of_mem_Ico d hq0 hq_mono v j hj1' hj2']
    have hosc := ht_osc j (γ s) (t j.castSucc)
      (NNReal.coe_le_coe.mp ((hγ_apply s).symm ▸ hmaps.1))
      (NNReal.coe_lt_coe.mp ((hγ_apply s).symm ▸ hmaps.2)) le_rfl
      (ht_mono j.castSucc_lt_succ)
    linarith [dist_triangle (x (γ s)) (x (t j.castSucc)) (d (v j.castSucc)), hv_close j.castSucc]

/-- For any separable pseudometric space `E`, `SkorokhodSpace E` is separable under the
Skorokhod $J_1$ topology. -/
instance instSeparableSpace {E : Type*} [PseudoMetricSpace E] [SeparableSpace E] :
    SeparableSpace (SkorokhodSpace E) := by
  by_cases hne : Nonempty E
  · rcases TopologicalSpace.exists_dense_seq E with ⟨d, hd⟩
    refine ⟨⟨Set.range (fun p : (k : ℕ) × (Fin (k + 2) → ℚ≥0) × (Fin (k + 2) → ℕ) ↦
        ratStepPath d p.1 p.2.1 p.2.2), Set.countable_range _, fun x ↦ ?_⟩⟩
    rw [mem_closure_iff_nhds_basis (nhds_hasBasis x)]
    rintro ⟨T, ε⟩ hε
    rcases exists_ratStepPath_close hd x T hε with ⟨k, _, q, v, _, _, _, _, _, _, _, _, γ, hγ⟩
    exact ⟨ratStepPath d k q v, ⟨⟨k, q, v⟩, rfl⟩, ⟨γ, hγ⟩⟩
  · have : IsEmpty (SkorokhodSpace E) := ⟨fun x ↦ hne ⟨x 0⟩⟩
    exact inferInstance

/-- For any separable pseudometric space `E`, `SkorokhodSpace E` is second-countable under the
Skorokhod $J_1$ topology. -/
instance instSecondCountableTopologyOfSeparable {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] : SecondCountableTopology (SkorokhodSpace E) :=
  UniformSpace.secondCountable_of_separable (SkorokhodSpace E)

end Separability

/-! ### 3. Cylindrical $\sigma$-Algebra and Borel Coincidence on `SkorokhodSpace E` -/

section BorelAndCylindrical

/-- The cylindrical $\sigma$-algebra on `SkorokhodSpace E`, generated by all coordinate evaluation
maps $x \mapsto x(t)$ for $t \in \mathbb{R}_{\ge 0}$. Declared as a `def` (never an `instance`) to
avoid typeclass diamonds with the canonical Borel measurable space
`SkorokhodSpace.instMeasurableSpace`. -/
@[instance_reducible]
def cylindricalSigmaAlgebra (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    MeasurableSpace (SkorokhodSpace E) :=
  ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : SkorokhodSpace E ↦ x t) inferInstance

/-- Definitional unfolding of `cylindricalSigmaAlgebra`. -/
lemma cylindricalSigmaAlgebra_def (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    cylindricalSigmaAlgebra E =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : SkorokhodSpace E ↦ x t) inferInstance := by rfl

/-- For any separable pseudometric Borel space `E` and any time $t \in \mathbb{R}_{\ge 0}$,
coordinate evaluation $x \mapsto x(t)$ is Borel measurable on `SkorokhodSpace E`. -/
@[fun_prop]
theorem measurable_eval_of_separable {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace E ↦ x t) := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hdist : ∀ z : E, Measurable (fun x : SkorokhodSpace E ↦ dist z (x t)) := fun z ↦ by
    have hlip : LipschitzWith 1 (dist z) := LipschitzWith.dist_right z
    have hcont : Continuous (map (dist z) hlip.continuous) :=
      continuous_map_of_lipschitzWith hlip
    exact (SkorokhodSpace.measurable_eval t).comp hcont.measurable
  have hbasis : IsTopologicalBasis {B : Set E | ∃ (z : E) (r : ℝ), B = Metric.ball z r} :=
    isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨z, r, rfl⟩; exact Metric.isOpen_ball)
      fun a u ha hu ↦ by
        rcases Metric.isOpen_iff.mp hu a ha with ⟨r, hr, hsub⟩
        exact ⟨Metric.ball a r, ⟨a, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  rw [BorelSpace.measurable_eq (α := E), hbasis.borel_eq_generateFrom]
  refine measurable_generateFrom ?_
  rintro _ ⟨z, r, rfl⟩
  have hpre : (fun x : SkorokhodSpace E ↦ x t) ⁻¹' Metric.ball z r =
      {x : SkorokhodSpace E | dist z (x t) < r} := by
    ext x; simp [Metric.mem_ball, dist_comm]
  rw [hpre]
  exact measurableSet_lt (hdist z) measurable_const

private lemma measurable_eval_cylindrical {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (t : ℝ≥0) :
    @Measurable (SkorokhodSpace E) E (cylindricalSigmaAlgebra E) inferInstance
      (fun x : SkorokhodSpace E ↦ x t) :=
  Measurable.of_comap_le
    (le_iSup (fun s : ℝ≥0 ↦ MeasurableSpace.comap (fun x : SkorokhodSpace E ↦ x s) inferInstance) t)

private def IsGoodHalfLineKnots {k : ℕ} (q : Fin (k + 2) → ℚ≥0) (r δ : ℚ)
    (a : Fin (k + 2) → ℚ≥0) : Prop :=
  a 0 = 0 ∧
    (∀ j : Fin (k + 1), (δ : ℝ) ≤ ((a j.succ : ℚ≥0) : ℝ) - ((a j.castSucc : ℚ≥0) : ℝ)) ∧
    (∀ i : Fin (k + 2), |((a i : ℚ≥0) : ℝ) - ((q i : ℚ≥0) : ℝ)| ≤ (r : ℝ))

private def halfLineStepCylEvent {E : Type*} [PseudoMetricSpace E] (d : ℕ → E) {k : ℕ}
    (v : Fin (k + 2) → ℕ) (r : ℚ) (m : ℕ) (a : Fin (k + 2) → ℚ≥0) : Set (SkorokhodSpace E) :=
  ⋂ (j : Fin (k + 1)) (u : ℚ≥0)
    (_ : ((a j.castSucc : ℚ≥0) : ℝ) + 1 / ((m : ℝ) + 1) < ((u : ℚ≥0) : ℝ) ∧
      ((u : ℚ≥0) : ℝ) < ((a j.succ : ℚ≥0) : ℝ) - 1 / ((m : ℝ) + 1)),
    {y : SkorokhodSpace E | dist (y (u : ℝ≥0)) (d (v j.castSucc)) ≤ (r : ℝ)}

private lemma measurableSet_halfLineStepCylEvent {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ → E) {k : ℕ} (v : Fin (k + 2) → ℕ)
    (r : ℚ) (m : ℕ) (a : Fin (k + 2) → ℚ≥0) :
    MeasurableSet[cylindricalSigmaAlgebra E] (halfLineStepCylEvent d v r m a) := by
  have hball : ∀ (t : ℝ≥0) (c : E),
      MeasurableSet[cylindricalSigmaAlgebra E] {y : SkorokhodSpace E | dist (y t) c ≤ (r : ℝ)} :=
    fun t c ↦ by
      rw [show {y : SkorokhodSpace E | dist (y t) c ≤ (r : ℝ)} =
        (fun y : SkorokhodSpace E ↦ y t) ⁻¹' Metric.closedBall c (r : ℝ) by
        ext y; simp [Metric.mem_closedBall]]
      exact measurable_eval_cylindrical t Metric.isClosed_closedBall.measurableSet
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun u ↦
    MeasurableSet.iInter fun _ ↦ hball (u : ℝ≥0) _

private def stepCylNbhd {E : Type*} [PseudoMetricSpace E] (d : ℕ → E) {k : ℕ}
    (q : Fin (k + 2) → ℚ≥0) (v : Fin (k + 2) → ℕ) (r₀ : ℚ) : Set (SkorokhodSpace E) :=
  ⋃ (r : {r : ℚ // 0 < (r : ℝ) ∧ (r : ℝ) < (r₀ : ℝ)}) (δ : {δ : ℚ // 0 < (δ : ℝ)}),
    ⋂ m : ℕ, ⋃ a : {a : Fin (k + 2) → ℚ≥0 // IsGoodHalfLineKnots q r.val δ.val a},
      halfLineStepCylEvent d v r.val m a.val

private lemma measurableSet_stepCylNbhd {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ → E) {k : ℕ}
    (q : Fin (k + 2) → ℚ≥0) (v : Fin (k + 2) → ℕ) (r₀ : ℚ) :
    MeasurableSet[cylindricalSigmaAlgebra E] (stepCylNbhd d q v r₀) :=
  MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun a ↦
      measurableSet_halfLineStepCylEvent d v r.val m a.val

private lemma mem_stepCylNbhd_of_osc_partition {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) {k : ℕ} {t : Fin (k + 2) → ℝ≥0} {q : Fin (k + 2) → ℚ≥0} {v : Fin (k + 2) → ℕ}
    {r₀ : ℚ} (ht0 : t 0 = 0) (ht_mono : StrictMono t) (hr₀ : 0 < (r₀ : ℝ))
    {x : SkorokhodSpace E}
    (hosc : ∀ (j : Fin (k + 1)) (u w : ℝ≥0),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ w → w < t j.succ →
        dist (x u) (x w) < (r₀ : ℝ) / 4)
    (hq_close : ∀ i : Fin (k + 2), |((q i : ℚ≥0) : ℝ) - (t i : ℝ)| < (r₀ : ℝ) / 2)
    (hv_close : ∀ i : Fin (k + 2), dist (x (t i)) (d (v i)) < (r₀ : ℝ) / 4) :
    x ∈ stepCylNbhd d q v r₀ := by
  let gap : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono j.castSucc_lt_succ))
  rcases exists_rat_btwn (show (r₀ : ℝ) / 2 < (r₀ : ℝ) by linarith) with ⟨r, hr1, hr2⟩
  rcases exists_rat_btwn (half_pos hgap_pos) with ⟨δ, hδ_pos, hδ_lt⟩
  refine mem_iUnion.mpr ⟨⟨r, by linarith, hr2⟩,
    mem_iUnion.mpr ⟨⟨δ, hδ_pos⟩, mem_iInter.mpr fun m ↦ ?_⟩⟩
  let η : ℝ := min (1 / ((m : ℝ) + 1)) (min (gap / 4) ((r : ℝ) - (r₀ : ℝ) / 2))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by linarith) (sub_pos.mpr hr1))
  rcases exists_rat_approx_nnreal_partition ht0 hη with ⟨a, ha0, ha_close⟩
  have ha_good : IsGoodHalfLineKnots q r δ a := ⟨ha0, fun j ↦ by
      have hgap_j : gap ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
        Finset.inf'_le (fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ))
          (Finset.mem_univ j)
      have hη_gap : η ≤ gap / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp (ha_close j.succ)).1, (abs_lt.mp (ha_close j.castSucc)).2],
    fun i ↦ by
      have hη_r : η ≤ (r : ℝ) - (r₀ : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hqt : |(t i : ℝ) - ((q i : ℚ≥0) : ℝ)| < (r₀ : ℝ) / 2 := by
        rw [abs_sub_comm]; exact hq_close i
      linarith [abs_sub_le ((a i : ℚ≥0) : ℝ) (t i : ℝ) ((q i : ℚ≥0) : ℝ), ha_close i]⟩
  refine mem_iUnion.mpr ⟨⟨a, ha_good⟩, ?_⟩
  simp only [halfLineStepCylEvent, mem_iInter, mem_ofPred_eq]
  intro j u ⟨hu1, hu2⟩
  have hη_m : η ≤ 1 / ((m : ℝ) + 1) := min_le_left _ _
  have hu_ge : t j.castSucc ≤ (u : ℝ≥0) := NNReal.coe_le_coe.mp (by
    have := (abs_lt.mp (ha_close j.castSucc)).1
    change (t j.castSucc : ℝ) ≤ ((u : ℚ≥0) : ℝ); linarith)
  have hu_lt : (u : ℝ≥0) < t j.succ := NNReal.coe_lt_coe.mp (by
    have := (abs_lt.mp (ha_close j.succ)).2
    change ((u : ℚ≥0) : ℝ) < (t j.succ : ℝ); linarith)
  have h1 := hosc j (u : ℝ≥0) (t j.castSucc) hu_ge hu_lt le_rfl (ht_mono j.castSucc_lt_succ)
  linarith [dist_triangle (x (u : ℝ≥0)) (x (t j.castSucc)) (d (v j.castSucc)), hv_close j.castSucc]

private lemma skorokhodCostAt_lt_of_mem_stepCylNbhd {E : Type*} [PseudoMetricSpace E]
    (d : ℕ → E) {k : ℕ} {q : Fin (k + 2) → ℚ≥0} (hq0 : q 0 = 0) (hq : StrictMono q)
    (v : Fin (k + 2) → ℕ) {T : ℝ≥0} {r₀ : ℚ}
    (hT_lt : (T : ℝ) + (r₀ : ℝ) ≤ ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ))
    {y : SkorokhodSpace E} (hy : y ∈ stepCylNbhd d q v r₀) :
    ∃ γ : TimeChange, skorokhodCostAt (ratStepPath d k q v) y T γ < (r₀ : ℝ) := by
  rcases mem_iUnion.mp hy with ⟨r, hr⟩
  rcases mem_iUnion.mp hr with ⟨δ, hδ⟩
  have happrox : ∀ m : ℕ, ∃ a : {a : Fin (k + 2) → ℚ≥0 // IsGoodHalfLineKnots q r.val δ.val a},
      y ∈ halfLineStepCylEvent d v r.val m a.val := fun m ↦ mem_iUnion.mp (mem_iInter.mp hδ m)
  choose a ha_mem using happrox
  let M : ℝ := ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ) + (r.val : ℝ)
  have ha_in_K : ∀ m : ℕ, (fun i : Fin (k + 2) ↦ ((a m).val i : ℝ)) ∈
      Set.univ.pi fun _ : Fin (k + 2) ↦ Set.Icc (0 : ℝ) M := fun m i _ ↦ by
    refine ⟨NNRat.cast_nonneg _, ?_⟩
    have h1 := (abs_le.mp ((a m).property.2.2 i)).2
    have h2 : ((q i : ℚ≥0) : ℝ) ≤ ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ) := by
      exact_mod_cast hq.monotone (Fin.le_last i)
    dsimp only [M]; linarith
  rcases (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq ha_in_K with
    ⟨s, _, φ, hφ_mono, hφ⟩
  have hφ_coord :
      ∀ i : Fin (k + 2), Tendsto (fun p ↦ (((a (φ p)).val i : ℚ≥0) : ℝ)) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hφ
  have h_inv_zero : Tendsto (fun p ↦ 1 / ((φ p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hs0 : s 0 = 0 := tendsto_nhds_unique (hφ_coord 0) (by simp [fun p ↦ (a (φ p)).property.1])
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have := ge_of_tendsto ((hφ_coord j.succ).sub (hφ_coord j.castSucc))
      (Eventually.of_forall fun p ↦ (a (φ p)).property.2.1 j)
    linarith [δ.property]
  have hs_close : ∀ i : Fin (k + 2), |((q i : ℚ≥0) : ℝ) - s i| ≤ (r.val : ℝ) := fun i ↦ by
    rw [abs_sub_comm]
    exact le_of_tendsto ((hφ_coord i).sub tendsto_const_nhds).abs
      (Eventually.of_forall fun p ↦ (a (φ p)).property.2.2 i)
  have hy_Ico : ∀ (j : Fin (k + 1)) (t : ℝ≥0),
      s j.castSucc ≤ (t : ℝ) → (t : ℝ) < s j.succ →
      dist (y t) (d (v j.castSucc)) ≤ (r.val : ℝ) := fun j t ht1 ht2 ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases exists_delta_right_nnreal y t hε with ⟨δ', hδ', hδ'_lt⟩
    rcases exists_rat_btwn (lt_min ht2 (lt_add_of_pos_right (t : ℝ) hδ')) with ⟨u₀, hu1, hu2⟩
    have hu_nn : (0 : ℚ) ≤ u₀ := by exact_mod_cast (NNReal.coe_nonneg t).trans hu1.le
    let u : ℚ≥0 := ⟨u₀, hu_nn⟩
    have hleft : Tendsto (fun p ↦ (((a (φ p)).val j.castSucc : ℚ≥0) : ℝ) + 1 / ((φ p : ℝ) + 1))
        atTop (𝓝 (s j.castSucc)) := by simpa using (hφ_coord j.castSucc).add h_inv_zero
    have hright : Tendsto (fun p ↦ (((a (φ p)).val j.succ : ℚ≥0) : ℝ) - 1 / ((φ p : ℝ) + 1))
        atTop (𝓝 (s j.succ)) := by simpa using (hφ_coord j.succ).sub h_inv_zero
    have hu_lt_s : ((u : ℚ≥0) : ℝ) < s j.succ := hu2.trans_le (min_le_left _ _)
    rcases ((tendsto_order.mp hleft).2 _ (ht1.trans_lt hu1) |>.and
      ((tendsto_order.mp hright).1 _ hu_lt_s)).exists with ⟨p, hp1, hp2⟩
    have hmem := ha_mem (φ p)
    simp only [halfLineStepCylEvent, mem_iInter, mem_ofPred_eq] at hmem
    have h1 : dist (y (u : ℝ≥0)) (d (v j.castSucc)) ≤ (r.val : ℝ) := hmem j u ⟨hp1, hp2⟩
    have h2 : dist (y (u : ℝ≥0)) (y t) < ε :=
      hδ'_lt (u : ℝ≥0) (by exact_mod_cast hu1.le)
        (by exact_mod_cast hu2.trans_le (min_le_right _ _))
    linarith [dist_triangle (y t) (y (u : ℝ≥0)) (d (v j.castSucc)), dist_comm (y t) (y (u : ℝ≥0))]
  have hq0_r : ((q 0 : ℚ≥0) : ℝ) = 0 := by simp [hq0]
  have hq_mono_r : StrictMono (fun i ↦ ((q i : ℚ≥0) : ℝ)) := fun _ _ hab ↦ by
    simpa using Rat.cast_lt (K := ℝ).mpr (NNRat.coe_lt_coe.mpr (hq hab))
  let γ : TimeChange := pwLinearTimeChange hs0 hs_mono hq0_r hq_mono_r
  have hγ_apply : ∀ t : ℝ≥0,
      (γ t : ℝ) = pwLinearHalfLine k s (fun i ↦ ((q i : ℚ≥0) : ℝ)) (t : ℝ) := fun _ ↦ rfl
  have hT_lt_s : (T : ℝ) < s (Fin.last (k + 1)) := by
    have h1 := (abs_le.mp (hs_close (Fin.last (k + 1)))).2
    linarith [r.property.2]
  refine ⟨γ, (skorokhodCostAt_le_iff.mpr ⟨timeDistortion_le fun t _ ↦ ?_,
    distSupAt_le fun t ht ↦ ?_⟩).trans_lt r.property.2⟩
  · rw [hγ_apply]
    exact pwLinearHalfLine_sub_self_abs_le hs0 hs_mono hq0_r hs_close t.val_nonneg
  · have ht_lt : (t : ℝ) < s (Fin.last (k + 1)) := (NNReal.coe_le_coe.mpr ht).trans_lt hT_lt_s
    rcases exists_mem_Ico_of_partition hs0 t.val_nonneg ht_lt with ⟨j, hj1, hj2⟩
    have hmaps := pwLinearHalfLine_maps_Ico hs_mono hq_mono_r hq0_r j hj1 hj2
    have hγt1 : (q j.castSucc : ℝ≥0) ≤ γ t :=
      NNReal.coe_le_coe.mp ((hγ_apply t).symm ▸ hmaps.1)
    have hγt2 : γ t < (q j.succ : ℝ≥0) :=
      NNReal.coe_lt_coe.mp ((hγ_apply t).symm ▸ hmaps.2)
    rw [ratStepPath_apply_of_mem_Ico d hq0 hq v j hγt1 hγt2, dist_comm]
    exact hy_Ico j t hj1 hj2

private lemma skorokhodCostAt_trans_lt {E : Type*} [PseudoMetricSpace E]
    {x z y : SkorokhodSpace E} {T : ℝ≥0} {r : ℝ} (hr : 0 < r)
    {γ₁ γ₂ : TimeChange} (hγ₁ : skorokhodCostAt x z (T + Real.toNNReal r) γ₁ < r)
    (hγ₂ : skorokhodCostAt z y T γ₂ < r) :
    skorokhodCostAt x y T (γ₂.trans γ₁) < r + r := by
  have hγ₂_le : ∀ s ≤ T, γ₂ s ≤ T + Real.toNNReal r := fun s hs ↦ by
    have h1 := ((abs_coe_sub_le_timeDistortion γ₂ hs).trans
      (timeDistortion_le_skorokhodCostAt z y T γ₂)).trans_lt hγ₂
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hr.le]
    have hsc : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs
    linarith [(abs_lt.mp h1).2]
  refine (skorokhodCostAt_le_iff.mpr ⟨timeDistortion_le fun s hs ↦ ?_,
    distSupAt_le fun s hs ↦ ?_⟩).trans_lt (add_lt_add hγ₁ hγ₂)
  · exact (abs_sub_le _ (γ₂ s : ℝ) _).trans (add_le_add
      ((abs_coe_sub_le_timeDistortion γ₁ (hγ₂_le s hs)).trans
        (timeDistortion_le_skorokhodCostAt x z _ γ₁))
      ((abs_coe_sub_le_timeDistortion γ₂ hs).trans
        (timeDistortion_le_skorokhodCostAt z y T γ₂)))
  · exact (dist_triangle _ (z (γ₂ s)) _).trans (add_le_add
      ((dist_le_distSupAt x z γ₁ (hγ₂_le s hs)).trans (distSupAt_le_skorokhodCostAt x z _ γ₁))
      ((dist_le_distSupAt z y γ₂ hs).trans (distSupAt_le_skorokhodCostAt z y T γ₂)))

/-- For any separable pseudometric Borel space `E`, the Borel $\sigma$-algebra on
`SkorokhodSpace E` coincides with the cylindrical $\sigma$-algebra `cylindricalSigmaAlgebra E`
generated by all coordinate evaluations. -/
theorem borel_eq_cylindricalSigmaAlgebra {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    borel (SkorokhodSpace E) = cylindricalSigmaAlgebra E := by
  refine le_antisymm ?_ (iSup_le fun t ↦
    (measurable_iff_comap_le (m₁ := borel (SkorokhodSpace E))).mp (measurable_eval_of_separable t))
  by_cases hne : Nonempty E
  · rcases TopologicalSpace.exists_dense_seq E with ⟨d, hd⟩
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let idx := (k : ℕ) × {q : Fin (k + 2) → ℚ≥0 // q 0 = 0 ∧ StrictMono q} ×
      (Fin (k + 2) → ℕ) × {r₀ : ℚ // 0 < r₀}
    let good : Set idx := {p | stepCylNbhd d p.2.1.val p.2.2.1 p.2.2.2.val ⊆ U}
    have hU_eq : U = ⋃ p ∈ good, stepCylNbhd d p.2.1.val p.2.2.1 p.2.2.2.val := by
      refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
      rcases isOpen_iff.mp hU x hxU with ⟨T, ε, hε, hnbhd⟩
      rcases exists_rat_btwn (show (0 : ℝ) < ε / 4 by linarith) with ⟨r₀, hr₀_pos, hr₀_lt⟩
      have hr₀_q : (0 : ℚ) < r₀ := by exact_mod_cast hr₀_pos
      let T' : ℝ≥0 := T + Real.toNNReal (r₀ : ℝ)
      rcases exists_ratStepPath_close hd x T' hr₀_pos with
        ⟨k, t, q, v, ht0, ht_last, ht_mono, hq0, hq_mono, ht_osc, hq_close, hv_close, γ₁, hγ₁⟩
      have hT_le_q : (T : ℝ) + (r₀ : ℝ) ≤ ((q (Fin.last (k + 1)) : ℚ≥0) : ℝ) := by
        have h1 := (abs_lt.mp ((hq_close (Fin.last (k + 1))).trans_le (min_le_right _ _))).1
        have htl : (t (Fin.last (k + 1)) : ℝ) = (T : ℝ) + (r₀ : ℝ) + 1 := by
          simp [ht_last, T', Real.coe_toNNReal _ hr₀_pos.le]
        linarith
      let p : idx := ⟨k, ⟨q, hq0, hq_mono⟩, v, ⟨r₀, hr₀_q⟩⟩
      have hx_mem : x ∈ stepCylNbhd d q v r₀ :=
        mem_stepCylNbhd_of_osc_partition d ht0 ht_mono hr₀_pos ht_osc
          (fun i ↦ (hq_close i).trans_le (min_le_left _ _)) hv_close
      have hp_good : p ∈ good := fun y hy ↦ by
        rcases skorokhodCostAt_lt_of_mem_stepCylNbhd d hq0 hq_mono v hT_le_q hy with ⟨γ₂, hγ₂⟩
        exact hnbhd y ⟨γ₂.trans γ₁,
          (skorokhodCostAt_trans_lt hr₀_pos hγ₁ hγ₂).trans (by linarith)⟩
      exact mem_iUnion₂.mpr ⟨p, hp_good, hx_mem⟩
    rw [hU_eq]
    exact MeasurableSet.biUnion (Set.to_countable good) fun p _ ↦
      measurableSet_stepCylNbhd d p.2.1.val p.2.2.1 p.2.2.2.val
  · have : IsEmpty (SkorokhodSpace E) := ⟨fun x ↦ hne ⟨x 0⟩⟩
    intro S _
    rw [Set.eq_empty_of_isEmpty S]
    exact @MeasurableSet.empty _ (cylindricalSigmaAlgebra E)

/-- The canonical `MeasurableSpace (SkorokhodSpace E)` instance coincides with
`cylindricalSigmaAlgebra E` whenever `E` is a separable pseudometric Borel space. -/
theorem instMeasurableSpace_eq_cylindricalSigmaAlgebra {E : Type*} [PseudoMetricSpace E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    (inferInstance : MeasurableSpace (SkorokhodSpace E)) = cylindricalSigmaAlgebra E :=
  (BorelSpace.measurable_eq (α := SkorokhodSpace E)).trans borel_eq_cylindricalSigmaAlgebra

end BorelAndCylindrical

end ProbabilityTheory.SkorokhodSpace
