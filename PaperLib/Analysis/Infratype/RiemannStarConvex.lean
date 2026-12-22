module

public import PaperLib.Analysis.Infratype.RiemannSumSelection
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Star-Shapedness and Nonemptiness of Riemann Sum Limit Sets in Separable Banach Spaces

This module proves Kadets' star-shapedness theorem and existence of Riemann sum limits for bounded
vector-valued functions `f : ℝ → E` on `[0, 1]` taking values in a separable real Banach space `E`.

Using `PaperLib.RiemannSum.measurablePartitionSeq` and
`PaperLib.RiemannSum.measurableSelectionLimit` from
`PaperLib.Analysis.Infratype.RiemannSumSelection`, the Bochner integral
`x₀ = ∫ t in Set.Icc (0 : ℝ) 1, PaperLib.RiemannSum.measurableSelectionLimit f hM t` lies in
`PaperLib.RiemannSum.limitSet f` and is a star center of `PaperLib.RiemannSum.limitSet f`.

## Main declarations

- `PaperLib.RiemannSum.exists_starConvex_limitSet_of_separableSpace`
- `PaperLib.RiemannSum.nonempty_limitSet_of_separableSpace`

## References

* Denys Slobodianiuk, *The set of limits of Riemann integral sums of a multifunction and Banach
  space geometry*, arXiv:2308.03178 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal

namespace PaperLib.RiemannSum

section StarConvexSeparable

private lemma volume_Icc_ne_top_of_subset {s : Set ℝ} (hs : s ⊆ Set.Icc (0 : ℝ) 1) :
    volume s ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hs)

private lemma volume_sdiff_add_toReal {A B : Set ℝ} (hB_meas : MeasurableSet B) (hBA : B ⊆ A)
    (hA_fin : volume A ≠ ∞) :
    (volume (A \ B)).toReal + (volume B).toReal = (volume A).toReal := by
  have hsplit : volume (A \ B) + volume B = volume A := by
    have h := measure_sdiff_add_inter (μ := volume) A hB_meas
    rwa [Set.inter_eq_right.2 hBA] at h
  have hB_fin : volume B ≠ ∞ := ne_top_of_le_ne_top hA_fin (measure_mono hBA)
  have hd_fin : volume (A \ B) ≠ ∞ := ne_top_of_le_ne_top hA_fin (measure_mono Set.sdiff_subset)
  have htr := congrArg ENNReal.toReal hsplit
  rwa [ENNReal.toReal_add hd_fin hB_fin] at htr

private lemma pairwise_disjoint_pts_Ioo (P : TaggedPartition) :
    Pairwise fun i₁ i₂ : Fin P.size ↦
      Disjoint (Set.Ioo (P.pts i₁.castSucc) (P.pts i₁.succ))
        (Set.Ioo (P.pts i₂.castSucc) (P.pts i₂.succ)) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : P.pts i₁.succ ≤ P.pts i₂.castSucc :=
      P.strictMono.monotone (by change i₁.val + 1 ≤ i₂.val; exact h)
    linarith [ht₁.2, ht₂.1]
  · have hle : P.pts i₂.succ ≤ P.pts i₁.castSucc :=
      P.strictMono.monotone (by change i₂.val + 1 ≤ i₁.val; exact h)
    linarith [ht₂.2, ht₁.1]

private lemma volume_Ioo_eq_ofReal {a b : ℝ} (hab : a ≤ b) :
    (volume (Set.Ioo a b)).toReal = b - a := by
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

private lemma tendsto_volume_thickening {K : Set ℝ} (hK : IsCompact K) (hK_Icc : K ⊆ Set.Icc 0 1) :
    Tendsto (fun m : ℕ ↦ volume (Metric.thickening (1 / ((m : ℝ) + 1)) K)) atTop
      (𝓝 (volume K)) := by
  let s : ℕ → Set ℝ := fun m ↦ Metric.thickening (1 / ((m : ℝ) + 1)) K
  have hs_meas : ∀ m, NullMeasurableSet (s m) volume := fun _ ↦
    Metric.isOpen_thickening.measurableSet.nullMeasurableSet
  have hs_anti : Antitone s := fun _ _ hm ↦ Metric.thickening_mono (by gcongr) K
  have hs_fin : ∃ m, volume (s m) ≠ ∞ := by
    refine ⟨0, ?_⟩
    have hsub : s 0 ⊆ Set.Icc (-1 : ℝ) 2 := by
      intro x hx
      rw [Metric.mem_thickening_iff] at hx
      obtain ⟨z, hzK, hxz⟩ := hx
      have hzIcc := hK_Icc hzK
      rw [Real.dist_eq, abs_lt] at hxz
      norm_num at hxz
      exact ⟨by linarith [hzIcc.1], by linarith [hzIcc.2]⟩
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)
  have hinter : (⋂ m : ℕ, s m) = K := by
    refine Set.Subset.antisymm ?_ (Set.subset_iInter fun m ↦
      Metric.self_subset_thickening (by positivity) K)
    have hclos : closure K = ⋂ δ ∈ Set.range (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)),
        Metric.thickening δ K := by
      refine Metric.closure_eq_iInter_thickening' K _ ?_ ?_
      · rintro _ ⟨m, rfl⟩
        exact Set.mem_Ioi.2 (by positivity)
      · intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        exact ⟨1 / ((m : ℝ) + 1), ⟨m, rfl⟩, by positivity, hm.le⟩
    rw [hK.isClosed.closure_eq] at hclos
    intro x hx
    rw [hclos]
    exact Set.mem_iInter₂.2 fun δ ⟨m, hm⟩ ↦ hm ▸ Set.mem_iInter.1 hx m
  have ht := tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  rwa [hinter] at ht

private structure CoveringData {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {M : ℝ} (n : ℕ)
    (P : MeasurablePartition E f M n) (F₀ : Finset (Fin n → ℕ)) where
  K : (Fin n → ℕ) → Set ℝ
  W : (Fin n → ℕ) → Set ℝ
  S_W : Finset ℝ
  K_compact : ∀ α ∈ F₀, IsCompact (K α)
  K_sub : ∀ α ∈ F₀, K α ⊆ P.D α
  W_meas : ∀ α ∈ F₀, MeasurableSet (W α)
  W_sup : ∀ α ∈ F₀, K α ⊆ W α
  W_sub_Icc : ∀ α ∈ F₀, W α ⊆ Set.Icc (0 : ℝ) 1
  W_disj : ∀ α₁ ∈ F₀, ∀ α₂ ∈ F₀, α₁ ≠ α₂ → Disjoint (W α₁) (W α₂)
  S_W_0 : (0 : ℝ) ∈ S_W
  S_W_1 : (1 : ℝ) ∈ S_W
  S_W_Icc : ∀ s ∈ S_W, s ∈ Set.Icc (0 : ℝ) 1
  Ioo_dichotomy : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    (∀ s ∈ S_W, s ∉ Set.Ioo a b) →
    (∃ α ∈ F₀, Set.Ioo a b ⊆ W α) ∨ (∀ α ∈ F₀, Disjoint (Set.Ioo a b) (W α))

private lemma exists_covering_of_measPart {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {M : ℝ} (n : ℕ) (P : MeasurablePartition E f M n) (F₀ : Finset (Fin n → ℕ))
    {η : ℝ} (hη : 0 < η) :
    ∃ cov : CoveringData n P F₀,
      (∑ α ∈ F₀, (volume (P.D α \ cov.K α)).toReal) < η ∧
      (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) < η := by
  classical
  have hD_fin : ∀ α, volume (P.D α) ≠ ∞ := fun α ↦ volume_Icc_ne_top_of_subset (P.sub_Icc α)
  let δ_per : ℝ := η / ((F₀.card : ℝ) + 1)
  have hδ_pos : 0 < δ_per := by positivity
  have hε_ne : ENNReal.ofReal δ_per ≠ 0 := (ENNReal.ofReal_pos.2 hδ_pos).ne'
  have hK_ex : ∀ α : Fin n → ℕ, ∃ K, K ⊆ P.D α ∧ IsCompact K ∧
      volume (P.D α \ K) < ENNReal.ofReal δ_per :=
    fun α ↦ (P.meas α).exists_isCompact_sdiff_lt (hD_fin α) hε_ne
  let K : (Fin n → ℕ) → Set ℝ := fun α ↦ (hK_ex α).choose
  have hK_sub : ∀ α, K α ⊆ P.D α := fun α ↦ (hK_ex α).choose_spec.1
  have hK_comp : ∀ α, IsCompact (K α) := fun α ↦ (hK_ex α).choose_spec.2.1
  have hK_diff : ∀ α, (volume (P.D α \ K α)).toReal < δ_per :=
    fun α ↦ ENNReal.toReal_lt_of_lt_ofReal (hK_ex α).choose_spec.2.2
  have hdisj_ex : ∀ α₁ ∈ F₀, ∀ α₂ ∈ F₀, α₁ ≠ α₂ →
      ∀ᶠ m : ℕ in atTop,
        Disjoint (Metric.thickening (1 / ((m : ℝ) + 1)) (K α₁))
          (Metric.thickening (1 / ((m : ℝ) + 1)) (K α₂)) := by
    intro α₁ _ α₂ _ hne
    have hdisj : Disjoint (K α₁) (K α₂) := (P.disj hne).mono (hK_sub α₁) (hK_sub α₂)
    obtain ⟨δ, hδ, hth⟩ := hdisj.exists_thickenings (hK_comp α₁) (hK_comp α₂).isClosed
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine Filter.eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hth.mono (Metric.thickening_mono (hdiv.trans hN.le) _)
      (Metric.thickening_mono (hdiv.trans hN.le) _)
  have hvol_ex : ∀ α ∈ F₀, ∀ᶠ m : ℕ in atTop,
      (volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α) \ K α)).toReal < δ_per := by
    intro α _
    have ht := tendsto_volume_thickening (hK_comp α) ((hK_sub α).trans (P.sub_Icc α))
    have hK_fin : volume (K α) ≠ ∞ := ne_top_of_le_ne_top (hD_fin α) (measure_mono (hK_sub α))
    have hvol_lt : ∀ᶠ m : ℕ in atTop,
        volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α)) <
          volume (K α) + ENNReal.ofReal δ_per :=
      ht.eventually (gt_mem_nhds (ENNReal.lt_add_right hK_fin hε_ne))
    refine hvol_lt.mono fun m hm ↦ ?_
    have hth_sub : K α ⊆ Metric.thickening (1 / ((m : ℝ) + 1)) (K α) :=
      Metric.self_subset_thickening (by positivity) (K α)
    have hsplit : volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α) \ K α) + volume (K α) =
        volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α)) := by
      have h := measure_sdiff_add_inter
        (μ := volume) (Metric.thickening (1 / ((m : ℝ) + 1)) (K α)) (hK_comp α).measurableSet
      rwa [Set.inter_eq_right.2 hth_sub] at h
    have hlt_enn : volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α) \ K α) <
        ENNReal.ofReal δ_per := by
      by_contra hnot
      push Not at hnot
      have hle : volume (K α) + ENNReal.ofReal δ_per ≤
          volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α)) := by
        rw [← hsplit, add_comm]
        exact add_le_add_left hnot _
      exact hm.not_ge hle
    exact ENNReal.toReal_lt_of_lt_ofReal hlt_enn
  have hall_disj : ∀ᶠ m : ℕ in atTop, ∀ α₁ ∈ F₀, ∀ α₂ ∈ F₀, α₁ ≠ α₂ →
      Disjoint (Metric.thickening (1 / ((m : ℝ) + 1)) (K α₁))
        (Metric.thickening (1 / ((m : ℝ) + 1)) (K α₂)) := by
    refine (Filter.eventually_all_finset F₀).2 fun α₁ hα₁ ↦
      (Filter.eventually_all_finset F₀).2 fun α₂ hα₂ ↦ ?_
    by_cases hne : α₁ ≠ α₂
    · exact (hdisj_ex α₁ hα₁ α₂ hα₂ hne).mono fun _ hm _ ↦ hm
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hne
  have hall_vol : ∀ᶠ m : ℕ in atTop, ∀ α ∈ F₀,
      (volume (Metric.thickening (1 / ((m : ℝ) + 1)) (K α) \ K α)).toReal < δ_per :=
    (Filter.eventually_all_finset F₀).2 hvol_ex
  obtain ⟨m₀, hm₀_disj, hm₀_vol⟩ := (hall_disj.and hall_vol).exists
  let r : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hcov_ball : ∀ α : Fin n → ℕ, ∃ C : Finset ℝ,
      (∀ x ∈ C, x ∈ K α) ∧ K α ⊆ ⋃ x ∈ C, Metric.ball x r := by
    intro α
    obtain ⟨B, hBK, hBfin, hBcov⟩ := (hK_comp α).elim_finite_subcover_image
      (c := fun x ↦ Metric.ball x r) (fun _ _ ↦ Metric.isOpen_ball)
      fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hr_pos)
    exact ⟨hBfin.toFinset, fun x hx ↦ hBK (hBfin.mem_toFinset.1 hx),
      by simpa [hBfin.coe_toFinset] using hBcov⟩
  let C : (Fin n → ℕ) → Finset ℝ := fun α ↦ (hcov_ball α).choose
  have hC_mem : ∀ α x, x ∈ C α → x ∈ K α := fun α x hx ↦ (hcov_ball α).choose_spec.1 x hx
  have hC_cov : ∀ α, K α ⊆ ⋃ x ∈ C α, Metric.ball x r := fun α ↦ (hcov_ball α).choose_spec.2
  let W : (Fin n → ℕ) → Set ℝ := fun α ↦ (⋃ x ∈ C α, Metric.ball x r) ∩ Set.Icc (0 : ℝ) 1
  have hW_meas : ∀ α, MeasurableSet (W α) := fun α ↦
    (MeasurableSet.biUnion (C α).countable_toSet fun _ _ ↦ Metric.isOpen_ball.measurableSet).inter
      measurableSet_Icc
  have hW_sup : ∀ α, K α ⊆ W α := fun α _ hx ↦
    ⟨hC_cov α hx, (hK_sub α).trans (P.sub_Icc α) hx⟩
  have hW_sub_th : ∀ α, W α ⊆ Metric.thickening r (K α) := by
    intro α t ht
    obtain ⟨x, hxC, htx⟩ := Set.mem_iUnion₂.1 ht.1
    exact Metric.ball_subset_thickening (hC_mem α x hxC) r htx
  let S_W : Finset ℝ := {(0 : ℝ), 1} ∪
    F₀.biUnion fun α ↦
      (C α).image (fun x ↦ max (0 : ℝ) (min 1 (x - r))) ∪
      (C α).image (fun x ↦ max (0 : ℝ) (min 1 (x + r)))
  have hS_W_0 : (0 : ℝ) ∈ S_W := Finset.mem_union_left _ (by simp)
  have hS_W_1 : (1 : ℝ) ∈ S_W := Finset.mem_union_left _ (by simp)
  have hS_W_Icc : ∀ s ∈ S_W, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs01 | hs_u
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs01
      rcases hs01 with rfl | rfl <;> norm_num
    · obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 hs_u
      rcases Finset.mem_union.1 hα with hL | hR
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hL
        exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hR
        exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdich : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ s ∈ S_W, s ∉ Set.Ioo a b) →
      (∃ α ∈ F₀, Set.Ioo a b ⊆ W α) ∨ (∀ α ∈ F₀, Disjoint (Set.Ioo a b) (W α)) := by
    intro a b ha _hab hb hno
    by_cases hex : ∃ α ∈ F₀, (Set.Ioo a b ∩ W α).Nonempty
    · refine Or.inl ?_
      obtain ⟨α, hαF, t, ht_Ioo, ht_W⟩ := hex
      obtain ⟨x, hxC, htx⟩ := Set.mem_iUnion₂.1 ht_W.1
      rw [Real.ball_eq_Ioo] at htx
      have hlo : x - r ≤ a := by
        by_contra hnot
        push Not at hnot
        have hmem : max (0 : ℝ) (min 1 (x - r)) ∈ S_W :=
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨α, hαF,
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hxC, rfl⟩)⟩)
        have heq : max (0 : ℝ) (min 1 (x - r)) = x - r := by
          have h0 : 0 ≤ x - r := by linarith
          have h1 : x - r ≤ 1 := by linarith [htx.1, ht_Ioo.2]
          rw [min_eq_right h1, max_eq_right h0]
        refine hno _ hmem ?_
        rw [heq]
        exact ⟨hnot, htx.1.trans ht_Ioo.2⟩
      have hhi : b ≤ x + r := by
        by_contra hnot
        push Not at hnot
        have hmem : max (0 : ℝ) (min 1 (x + r)) ∈ S_W :=
          Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨α, hαF,
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, hxC, rfl⟩)⟩)
        have heq : max (0 : ℝ) (min 1 (x + r)) = x + r := by
          have h0 : 0 ≤ x + r := by linarith [ht_Ioo.1, htx.2]
          have h1 : x + r ≤ 1 := by linarith
          rw [min_eq_right h1, max_eq_right h0]
        refine hno _ hmem ?_
        rw [heq]
        exact ⟨ht_Ioo.1.trans htx.2, hnot⟩
      refine ⟨α, hαF, fun y hy ↦
        ⟨Set.mem_iUnion₂.2 ⟨x, hxC, ?_⟩, ⟨ha.trans hy.1.le, hy.2.le.trans hb⟩⟩⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨hlo.trans_lt hy.1, hy.2.trans_le hhi⟩
    · push Not at hex
      exact Or.inr fun α hαF ↦ Set.disjoint_iff_inter_eq_empty.2 (hex α hαF)
  have hcard_lt : (F₀.card : ℝ) * δ_per < η := by
    dsimp [δ_per]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨{
    K := K
    W := W
    S_W := S_W
    K_compact := fun α _ ↦ hK_comp α
    K_sub := fun α _ ↦ hK_sub α
    W_meas := fun α _ ↦ hW_meas α
    W_sup := fun α _ ↦ hW_sup α
    W_sub_Icc := fun α _ _ ht ↦ ht.2
    W_disj := fun α₁ h₁ α₂ h₂ hne ↦
      (hm₀_disj α₁ h₁ α₂ h₂ hne).mono (hW_sub_th α₁) (hW_sub_th α₂)
    S_W_0 := hS_W_0
    S_W_1 := hS_W_1
    S_W_Icc := hS_W_Icc
    Ioo_dichotomy := hdich }, ?_, ?_⟩
  · calc ∑ α ∈ F₀, (volume (P.D α \ K α)).toReal
        ≤ ∑ _α ∈ F₀, δ_per := Finset.sum_le_sum fun α _ ↦ (hK_diff α).le
      _ = (F₀.card : ℝ) * δ_per := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < η := hcard_lt
  · calc ∑ α ∈ F₀, (volume (W α \ K α)).toReal
        ≤ ∑ α ∈ F₀, (volume (Metric.thickening r (K α) \ K α)).toReal := by
          refine Finset.sum_le_sum fun α _ ↦ ENNReal.toReal_mono ?_ ?_
          · refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
            have hth_sub : Metric.thickening r (K α) ⊆ Set.Icc (-1 : ℝ) 2 := by
              intro x hx
              rw [Metric.mem_thickening_iff] at hx
              obtain ⟨z, hzK, hxz⟩ := hx
              have hzIcc := (hK_sub α).trans (P.sub_Icc α) hzK
              have hr_le : r ≤ 1 := by
                dsimp [r]; rw [div_le_one (by positivity)]; linarith
              rw [Real.dist_eq, abs_lt] at hxz
              exact ⟨by linarith [hzIcc.1], by linarith [hzIcc.2]⟩
            exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
              (measure_mono hth_sub)
          · exact measure_mono (Set.sdiff_subset_sdiff_left (hW_sub_th α))
      _ ≤ ∑ _α ∈ F₀, δ_per := Finset.sum_le_sum fun α hα ↦ (hm₀_vol α hα).le
      _ = (F₀.card : ℝ) * δ_per := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < η := hcard_lt

private lemma Icc_subset_iUnion_Ioo_union_pts (Q : TaggedPartition) :
    Set.Icc (0 : ℝ) 1 ⊆ (⋃ i : Fin Q.size, Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) ∪
      Set.range Q.pts := by
  intro t ht
  by_cases hmem : t ∈ Set.range Q.pts
  · exact Or.inr hmem
  · refine Or.inl ?_
    let m : Finset (Fin (Q.size + 1)) := Finset.univ.filter fun j ↦ Q.pts j ≤ t
    have hm0 : (0 : Fin (Q.size + 1)) ∈ m := by simp [m, Q.pts_zero, ht.1]
    let j₀ := m.max' ⟨0, hm0⟩
    have hj₀_le : Q.pts j₀ ≤ t := (Finset.mem_filter.1 (Finset.max'_mem m ⟨0, hm0⟩)).2
    have hj₀_lt_t : Q.pts j₀ < t := lt_of_le_of_ne hj₀_le fun h ↦ hmem ⟨j₀, h⟩
    have hj₀_lt : j₀.val < Q.size := by
      by_contra hge
      have hlast : j₀ = Fin.last Q.size := by
        have := j₀.isLt
        ext; simp [Fin.val_last]; omega
      rw [hlast, Q.pts_last] at hj₀_lt_t
      linarith [ht.2]
    let i : Fin Q.size := ⟨j₀.val, hj₀_lt⟩
    refine Set.mem_iUnion.2 ⟨i, (Fin.ext rfl : i.castSucc = j₀) ▸ hj₀_lt_t, ?_⟩
    by_contra hnot
    push Not at hnot
    have hi_le := Finset.le_max' m i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
    change j₀.val + 1 ≤ j₀.val at hi_le
    omega

private lemma exists_partition_approx_of_covering {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeparableSpace E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M)
    {n : ℕ} (F₀ : Finset (Fin n → ℕ))
    (cov : CoveringData n (measurablePartitionSeq f hM n) F₀)
    (Q : TaggedPartition) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let P_n := measurablePartitionSeq f hM n
    ∃ P : TaggedPartition, P.mesh ≤ Q.mesh ∧
      ‖eval f P -
          (lam • eval f Q + (1 - lam) • ∫ t in Set.Icc (0 : ℝ) 1,
            measurableSelectionLimit f hM t)‖ ≤
        ((cov.S_W.card : ℝ) * Q.mesh +
          (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
          ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
          ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (8 * M + 8) +
        (1 / 2 : ℝ) ^ n * (M + 1) +
        ‖(∑ α ∈ F₀, (volume (P_n.D α)).toReal • P_n.val α) -
          ∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t‖ +
        ‖(∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t) -
          ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t‖ := by
  classical
  let P_n := measurablePartitionSeq f hM n
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let u : Fin Q.size → ℝ := fun i ↦
    min (Q.tag i) (Q.pts i.succ - lam * (Q.pts i.succ - Q.pts i.castSucc))
  let v : Fin Q.size → ℝ := fun i ↦ u i + lam * (Q.pts i.succ - Q.pts i.castSucc)
  have hu_ge : ∀ i, Q.pts i.castSucc ≤ u i := fun i ↦
    le_min (Q.tag_mem i).1 (by nlinarith [hlam1, (Q.sub_pos i).le])
  have huv_le : ∀ i, u i ≤ v i := fun i ↦
    le_add_of_nonneg_right (mul_nonneg hlam0 (Q.sub_pos i).le)
  have hv_le : ∀ i, v i ≤ Q.pts i.succ := fun i ↦ by
    dsimp [v, u]
    linarith [min_le_right (Q.tag i) (Q.pts i.succ - lam * (Q.pts i.succ - Q.pts i.castSucc))]
  have htag_u : ∀ i, u i ≤ Q.tag i := fun i ↦ min_le_left _ _
  have htag_v : ∀ i, Q.tag i ≤ v i := fun i ↦ by
    dsimp [v, u]
    rcases le_total (Q.tag i) (Q.pts i.succ - lam * (Q.pts i.succ - Q.pts i.castSucc)) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (mul_nonneg hlam0 (Q.sub_pos i).le)
    · rw [min_eq_right h]; linarith [(Q.tag_mem i).2]
  have hv_sub_u : ∀ i, v i - u i = lam * (Q.pts i.succ - Q.pts i.castSucc) := fun i ↦ by
    dsimp [v]; ring
  let S_new : Finset ℝ :=
    (Finset.univ.image Q.pts) ∪ (Finset.univ.biUnion fun i : Fin Q.size ↦ {u i, v i})
  have hS0 : (0 : ℝ) ∈ S_new :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, Q.pts_zero⟩)
  have hS1 : (1 : ℝ) ∈ S_new :=
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨Fin.last Q.size, Finset.mem_univ _, Q.pts_last⟩)
  have hS_Icc : ∀ s ∈ S_new, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hsQ | hsuv
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hsQ
      exact Q.pts_mem_Icc k
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hsuv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨(Q.pts_mem_Icc i.castSucc).1.trans (hu_ge i),
          (huv_le i).trans ((hv_le i).trans (Q.pts_mem_Icc i.succ).2)⟩
      · exact ⟨(Q.pts_mem_Icc i.castSucc).1.trans ((hu_ge i).trans (huv_le i)),
          (hv_le i).trans (Q.pts_mem_Icc i.succ).2⟩
  let remTag : ℝ → ℝ → ℝ := fun p q ↦
    if h : ∃ α ∈ F₀, (P_n.S α ∩ (Set.Ioo p q ∩ cov.K α)).Nonempty then
      h.choose_spec.2.some
    else p
  have hremTag_mem : ∀ p q, p < q → remTag p q ∈ Set.Icc p q := by
    intro p q hpq
    dsimp [remTag]
    split_ifs with h
    · exact Set.Ioo_subset_Icc_self h.choose_spec.2.some_mem.2.1
    · exact ⟨le_rfl, hpq.le⟩
  have hremTag_close : ∀ p q α, p < q → α ∈ F₀ → Set.Ioo p q ⊆ cov.W α →
      0 < volume (Set.Ioo p q ∩ cov.K α) →
      ‖f (remTag p q) - P_n.val α‖ ≤ (1 / 2 : ℝ) ^ n * (M + 1) := by
    intro p q α _hpq hαF hsub hpos
    have hB_meas : MeasurableSet (Set.Ioo p q ∩ cov.K α) :=
      measurableSet_Ioo.inter (cov.K_compact α hαF).measurableSet
    have hne : (P_n.S α ∩ (Set.Ioo p q ∩ cov.K α)).Nonempty :=
      exists_mem_inter_of_vol_eq (P_n.S_sub α) (P_n.meas α) (P_n.sub_Icc α) (P_n.vol_S α)
        hB_meas (Set.inter_subset_right.trans (cov.K_sub α hαF)) hpos
    have hex : ∃ α' ∈ F₀, (P_n.S α' ∩ (Set.Ioo p q ∩ cov.K α')).Nonempty := ⟨α, hαF, hne⟩
    dsimp [remTag]
    rw [dite_eq_left hex]
    have hspec := hex.choose_spec.2.some_mem
    have hα'_eq : hex.choose = α := by
      by_contra hne'
      exact Set.disjoint_left.1 (cov.W_disj _ hex.choose_spec.1 α hαF hne')
        (cov.W_sup _ hex.choose_spec.1 hspec.2.2) (hsub hspec.2.1)
    exact P_n.close α _ (hα'_eq ▸ hspec.1)
  let tagFun : ℝ → ℝ → ℝ := fun p q ↦
    if h : ∃ i : Fin Q.size, p = u i ∧ q = v i then Q.tag h.choose
    else remTag p q
  have htagFun : ∀ p q, p < q → tagFun p q ∈ Set.Icc p q := by
    intro p q hpq
    dsimp [tagFun]
    split_ifs with h
    · obtain ⟨hp, hq⟩ := h.choose_spec
      exact ⟨le_trans (le_of_eq hp) (htag_u h.choose),
        le_trans (htag_v h.choose) (le_of_eq hq.symm)⟩
    · exact hremTag_mem p q hpq
  let P := TaggedPartition.ofFinset S_new hS0 hS1 hS_Icc tagFun htagFun
  have hP_Q : ∀ j : Fin (Q.size + 1), ∃ k : Fin (P.size + 1), P.pts k = Q.pts j :=
    fun j ↦ TaggedPartition.exists_pts_ofFinset_eq S_new hS0 hS1 hS_Icc tagFun htagFun
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  have hP_mesh : P.mesh ≤ Q.mesh := TaggedPartition.mesh_le_of_sub P Q hP_Q
  have hno_Ioo_mid : ∀ i : Fin Q.size, ∀ s ∈ S_new, s ∉ Set.Ioo (u i) (v i) := by
    intro i s hs hs_Ioo
    rcases Finset.mem_union.1 hs with hsQ | hsuv
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hsQ
      have h1 : i.castSucc < k := Q.strictMono.lt_iff_lt.1 ((hu_ge i).trans_lt hs_Ioo.1)
      have h2 : k < i.succ := Q.strictMono.lt_iff_lt.1 (hs_Ioo.2.trans_le (hv_le i))
      change i.val < k.val at h1; change k.val < i.val + 1 at h2; omega
    · obtain ⟨i', -, hi'⟩ := Finset.mem_biUnion.1 hsuv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      have hs_in : s ∈ Set.Icc (Q.pts i'.castSucc) (Q.pts i'.succ) := by
        rcases hi' with rfl | rfl
        · exact ⟨hu_ge i', (huv_le i').trans (hv_le i')⟩
        · exact ⟨(hu_ge i').trans (huv_le i'), hv_le i'⟩
      by_cases hi_eq : i' = i
      · subst hi_eq
        rcases hi' with rfl | rfl <;> [exact hs_Ioo.1.ne rfl; exact hs_Ioo.2.ne rfl]
      · have hs_Q : s ∈ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) :=
          ⟨(hu_ge i).trans_lt hs_Ioo.1, hs_Ioo.2.trans_le (hv_le i)⟩
        rcases lt_or_gt_of_ne hi_eq with hlt | hlt
        · have hle : Q.pts i'.succ ≤ Q.pts i.castSucc :=
            Q.strictMono.monotone (by change i'.val + 1 ≤ i.val; exact hlt)
          linarith [hs_in.2, hs_Q.1]
        · have hle : Q.pts i.succ ≤ Q.pts i'.castSucc :=
            Q.strictMono.monotone (by change i.val + 1 ≤ i'.val; exact hlt)
          linarith [hs_in.1, hs_Q.2]
  have hi_unique_uv : ∀ (i₁ i₂ : Fin Q.size), u i₁ < v i₁ → u i₁ = u i₂ → v i₁ = v i₂ →
      i₁ = i₂ := by
    intro i₁ i₂ _ hu hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : Q.pts i₁.succ ≤ Q.pts i₂.castSucc :=
        Q.strictMono.monotone (by change i₁.val + 1 ≤ i₂.val; exact h)
      linarith [hv_le i₁, hu_ge i₂]
    · have hle : Q.pts i₂.succ ≤ Q.pts i₁.castSucc :=
        Q.strictMono.monotone (by change i₂.val + 1 ≤ i₁.val; exact h)
      linarith [hv_le i₂, hu_ge i₁]
  let isMid : Fin Q.size → Fin P.size → Prop :=
    fun i r ↦ P.pts r.castSucc = u i ∧ P.pts r.succ = v i
  let RemBlock : Fin Q.size → Finset (Fin P.size) :=
    fun i ↦ (P.subBlock Q i).filter fun r ↦ ¬ isMid i r
  have hP_sub_split : ∀ i : Fin Q.size,
      (∑ r ∈ P.subBlock Q i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) =
        (lam * (Q.pts i.succ - Q.pts i.castSucc)) • f (Q.tag i) +
          ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r)) ∧
      (∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) =
        (1 - lam) * (Q.pts i.succ - Q.pts i.castSucc)) := by
    intro i
    let MidBlock := (P.subBlock Q i).filter (isMid i)
    have hsplit_sum :
        ∑ r ∈ P.subBlock Q i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) =
          (∑ r ∈ MidBlock, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r)) +
            ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) :=
      (Finset.sum_filter_add_sum_filter_not (P.subBlock Q i) (isMid i) _).symm
    have hsplit_len :
        (∑ r ∈ MidBlock, (P.pts r.succ - P.pts r.castSucc)) +
            ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) =
          Q.pts i.succ - Q.pts i.castSucc := by
      rw [Finset.sum_filter_add_sum_filter_not,
        TaggedPartition.sum_subBlock_length P Q hP_Q i]
    by_cases huv_lt : u i < v i
    · have hu_S : u i ∈ S_new :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
      have hv_S : v i ∈ S_new :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
      obtain ⟨rM, hrM₀, hrM₁⟩ := TaggedPartition.exists_of_no_Ioo_ofFinset S_new hS0 hS1 hS_Icc
        tagFun htagFun hu_S hv_S huv_lt (hno_Ioo_mid i)
      have hrM_mem : rM ∈ MidBlock := by
        refine Finset.mem_filter.2 ⟨(TaggedPartition.mem_subBlock_iff P Q).2 ?_, hrM₀, hrM₁⟩
        exact ⟨hrM₀.symm ▸ hu_ge i, hrM₁.symm ▸ hv_le i⟩
      have hMid_eq : MidBlock = {rM} := by
        ext r
        refine ⟨fun hr ↦ Finset.mem_singleton.2 ?_, fun hr ↦ (Finset.mem_singleton.1 hr) ▸ hrM_mem⟩
        have hpts : P.pts r.castSucc = P.pts rM.castSucc :=
          (Finset.mem_filter.1 hr).2.1.trans hrM₀.symm
        exact Fin.ext (by simpa [Fin.ext_iff] using P.strictMono.injective hpts)
      have htag_rM : P.tag rM = Q.tag i := by
        dsimp only [P]
        rw [TaggedPartition.tag_ofFinset]
        change tagFun (P.pts rM.castSucc) (P.pts rM.succ) = Q.tag i
        rw [hrM₀, hrM₁]
        have hex : ∃ i' : Fin Q.size, u i = u i' ∧ v i = v i' := ⟨i, rfl, rfl⟩
        dsimp [tagFun]
        rw [dite_eq_left hex]
        exact congrArg Q.tag
          (hi_unique_uv i hex.choose huv_lt hex.choose_spec.1 hex.choose_spec.2).symm
      refine ⟨?_, ?_⟩
      · rw [hsplit_sum, hMid_eq, Finset.sum_singleton, hrM₀, hrM₁, hv_sub_u, htag_rM]
      · rw [hMid_eq, Finset.sum_singleton, hrM₀, hrM₁, hv_sub_u] at hsplit_len
        linarith
    · have huv_eq : u i = v i := le_antisymm (huv_le i) (not_lt.1 huv_lt)
      have hMid_empty : MidBlock = ∅ := by
        ext r
        simp only [MidBlock, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, isMid]
        intro _ h1 h2
        exact (P.strictMono r.castSucc_lt_succ).ne (h1.trans (huv_eq.trans h2.symm))
      have hlam_zero : lam * (Q.pts i.succ - Q.pts i.castSucc) = 0 := by
        rw [← hv_sub_u, huv_eq, sub_self]
      refine ⟨?_, ?_⟩
      · rw [hsplit_sum, hMid_empty, Finset.sum_empty, zero_add, hlam_zero, zero_smul, zero_add]
      · rw [hMid_empty, Finset.sum_empty, zero_add] at hsplit_len
        linarith
  have hP_eval_split : eval f P - lam • eval f Q =
      ∑ i : Fin Q.size, ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) := by
    rw [eval_def, TaggedPartition.sum_subBlock_eq P Q hP_Q, eval_def, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hP_sub_split i).1, smul_smul, add_sub_cancel_left]
  have hRemTag : ∀ (i : Fin Q.size) {r : Fin P.size}, r ∈ RemBlock i →
      P.tag r = remTag (P.pts r.castSucc) (P.pts r.succ) := by
    intro i r hr
    obtain ⟨hr_sub, hr_nmid⟩ := Finset.mem_filter.1 hr
    obtain ⟨hr_lo, hr_hi⟩ := (TaggedPartition.mem_subBlock_iff P Q).1 hr_sub
    dsimp only [P]
    rw [TaggedPartition.tag_ofFinset]
    change tagFun (P.pts r.castSucc) (P.pts r.succ) = remTag (P.pts r.castSucc) (P.pts r.succ)
    have hno : ¬ ∃ i' : Fin Q.size, P.pts r.castSucc = u i' ∧ P.pts r.succ = v i' := by
      rintro ⟨i', hi'₁, hi'₂⟩
      have hlt : P.pts r.castSucc < P.pts r.succ := P.strictMono r.castSucc_lt_succ
      have hi'_eq : i' = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hle : Q.pts i'.succ ≤ Q.pts i.castSucc :=
            Q.strictMono.monotone (by change i'.val + 1 ≤ i.val; exact h)
          linarith [hv_le i']
        · have hle : Q.pts i.succ ≤ Q.pts i'.castSucc :=
            Q.strictMono.monotone (by change i.val + 1 ≤ i'.val; exact h)
          linarith [hu_ge i']
      subst hi'_eq
      exact hr_nmid ⟨hi'₁, hi'₂⟩
    dsimp [tagFun]
    rw [dite_eq_right hno]
  let Good : Finset (Fin Q.size) := Finset.univ.filter fun i ↦
    ∃ α ∈ F₀, Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ⊆ cov.W α ∧
      0 < volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)
  let BadSplit : Finset (Fin Q.size) := Finset.univ.filter fun i ↦
    i ∉ Good ∧ ∃ s ∈ cov.S_W, s ∈ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)
  let BadEmpty : Finset (Fin Q.size) := Finset.univ.filter fun i ↦
    i ∉ Good ∧ ∀ s ∈ cov.S_W, s ∉ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)
  let GoodAlpha : (Fin n → ℕ) → Finset (Fin Q.size) := fun α ↦
    Good.filter fun i ↦ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ⊆ cov.W α
  have hGoodAlpha_disj : (F₀ : Set (Fin n → ℕ)).PairwiseDisjoint GoodAlpha := by
    intro α₁ h1 α₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.2 (Q.strictMono i.castSucc_lt_succ)
    exact Set.disjoint_left.1 (cov.W_disj α₁ h1 α₂ h2 hne)
      ((Finset.mem_filter.1 hi₁).2 ht) ((Finset.mem_filter.1 hi₂).2 ht)
  have hGood_biUnion : F₀.biUnion GoodAlpha = Good := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, GoodAlpha, Good]
    constructor
    · rintro ⟨α, _, hi, _⟩; exact hi
    · intro hi
      obtain ⟨α, hαF, hsub, _⟩ := hi.2
      exact ⟨α, hαF, hi, hsub⟩
  have hBadSplit_card : BadSplit.card ≤ cov.S_W.card := by
    let pickS : BadSplit → cov.S_W := fun i ↦
      ⟨(Finset.mem_filter.1 i.property).2.2.choose,
          (Finset.mem_filter.1 i.property).2.2.choose_spec.1⟩
    have hinj : Function.Injective pickS := by
      intro i₁ i₂ heq
      have h1 := (Finset.mem_filter.1 i₁.property).2.2.choose_spec.2
      have h2 := (Finset.mem_filter.1 i₂.property).2.2.choose_spec.2
      have hval : (pickS i₁).val = (pickS i₂).val := congrArg Subtype.val heq
      dsimp [pickS] at hval
      change (Finset.mem_filter.1 i₁.property).2.2.choose ∈
        Set.Ioo (Q.pts i₁.val.castSucc) (Q.pts i₁.val.succ) at h1
      change (Finset.mem_filter.1 i₂.property).2.2.choose ∈
        Set.Ioo (Q.pts i₂.val.castSucc) (Q.pts i₂.val.succ) at h2
      rw [hval] at h1
      ext
      by_contra hne
      have hne' : i₁.val ≠ i₂.val := fun h ↦ hne (congrArg Fin.val h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hle : Q.pts i₁.val.succ ≤ Q.pts i₂.val.castSucc :=
          Q.strictMono.monotone (by change i₁.val.val + 1 ≤ i₂.val.val; exact hlt)
        linarith [h1.2, h2.1]
      · have hle : Q.pts i₂.val.succ ≤ Q.pts i₁.val.castSucc :=
          Q.strictMono.monotone (by change i₂.val.val + 1 ≤ i₁.val.val; exact hlt)
        linarith [h2.2, h1.1]
    simpa using Fintype.card_le_of_injective pickS hinj
  have hBadSplit_len : ∑ i ∈ BadSplit, (Q.pts i.succ - Q.pts i.castSucc) ≤
      (cov.S_W.card : ℝ) * Q.mesh := by
    calc ∑ i ∈ BadSplit, (Q.pts i.succ - Q.pts i.castSucc)
        ≤ ∑ _i ∈ BadSplit, Q.mesh := Finset.sum_le_sum fun i _ ↦ Q.sub_le_mesh i
      _ = (BadSplit.card : ℝ) * Q.mesh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cov.S_W.card : ℝ) * Q.mesh :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hBadSplit_card) Q.mesh_pos.le
  have hBadEmpty_null : ∀ i ∈ BadEmpty, ∀ α ∈ F₀,
      volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) = 0 := by
    intro i hi α hαF
    obtain ⟨-, hi_ng, hi_no⟩ := Finset.mem_filter.1 hi
    rcases cov.Ioo_dichotomy _ _ (Q.pts_mem_Icc i.castSucc).1 (Q.strictMono i.castSucc_lt_succ)
        (Q.pts_mem_Icc i.succ).2 hi_no with ⟨β, hβF, hsub⟩ | hdisj
    · by_cases hαβ : α = β
      · subst hαβ
        by_contra hpos
        exact hi_ng (Finset.mem_filter.2 ⟨Finset.mem_univ _, α, hαF, hsub,
          pos_iff_ne_zero.2 hpos⟩)
      · have hdisj_W : Disjoint (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) (cov.K α) :=
          (cov.W_disj β hβF α hαF (Ne.symm hαβ)).mono hsub (cov.W_sup α hαF)
        rw [Set.disjoint_iff_inter_eq_empty.1 hdisj_W, measure_empty]
    · have hdisj_K : Disjoint (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) (cov.K α) :=
        (hdisj α hαF).mono_right (cov.W_sup α hαF)
      rw [Set.disjoint_iff_inter_eq_empty.1 hdisj_K, measure_empty]
  let K_union : Set ℝ := ⋃ α ∈ F₀, cov.K α
  have hK_union_meas : MeasurableSet K_union :=
    MeasurableSet.biUnion F₀.countable_toSet fun α hα ↦ (cov.K_compact α hα).measurableSet
  have hK_union_sub : K_union ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.iUnion₂_subset fun α hα ↦ (cov.K_sub α hα).trans (P_n.sub_Icc α)
  have hD_fin : ∀ α, volume (P_n.D α) ≠ ∞ := fun α ↦ volume_Icc_ne_top_of_subset (P_n.sub_Icc α)
  have hBadEmpty_len : ∑ i ∈ BadEmpty, (Q.pts i.succ - Q.pts i.castSucc) ≤
      (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal := by
    have hsub_K : ∀ i ∈ BadEmpty,
        volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) =
          volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \ K_union) := by
      intro i hi
      have hinter : Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \ K_union =
          Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \
            (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ K_union) := by
        ext x; simp
      rw [hinter]
      refine (measure_sdiff_null ?_).symm
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff F₀.countable_toSet).2 fun α hαF ↦
        hBadEmpty_null i hi α hαF
    have hbiUnion_le : (∑ i ∈ BadEmpty, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ))) ≤
        volume (Set.Icc (0 : ℝ) 1 \ K_union) := by
      have hdisj_diff : (BadEmpty : Set (Fin Q.size)).PairwiseDisjoint
          fun i ↦ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \ K_union :=
        fun i₁ _ i₂ _ hne ↦ (pairwise_disjoint_pts_Ioo Q hne).mono Set.sdiff_subset Set.sdiff_subset
      calc ∑ i ∈ BadEmpty, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ))
          = ∑ i ∈ BadEmpty, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \ K_union) :=
            Finset.sum_congr rfl fun i hi ↦ hsub_K i hi
        _ = volume (⋃ i ∈ BadEmpty, (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) \ K_union)) := by
            rw [← measure_biUnion_finset hdisj_diff fun _ _ ↦ measurableSet_Ioo.diff hK_union_meas]
        _ ≤ volume (Set.Icc (0 : ℝ) 1 \ K_union) := by
            refine measure_mono (Set.iUnion₂_subset fun i _ ↦ ?_)
            exact Set.sdiff_subset_sdiff_left fun t ht ↦
              ⟨(Q.pts_mem_Icc i.castSucc).1.trans ht.1.le,
                ht.2.le.trans (Q.pts_mem_Icc i.succ).2⟩
    have hK_vol : volume K_union = ∑ α ∈ F₀, volume (cov.K α) := by
      refine measure_biUnion_finset ?_ fun α hα ↦ (cov.K_compact α hα).measurableSet
      intro α₁ h1 α₂ h2 hne
      exact (cov.W_disj α₁ h1 α₂ h2 hne).mono (cov.W_sup α₁ h1) (cov.W_sup α₂ h2)
    have hK_fin : ∀ α ∈ F₀, volume (cov.K α) ≠ ∞ := fun α hα ↦
      ne_top_of_le_ne_top (hD_fin α) (measure_mono (cov.K_sub α hα))
    have hBad_real : ∑ i ∈ BadEmpty, (Q.pts i.succ - Q.pts i.castSucc) ≤
        (volume (Set.Icc (0 : ℝ) 1 \ K_union)).toReal := by
      have hfin_right : volume (Set.Icc (0 : ℝ) 1 \ K_union) ≠ ∞ :=
        volume_Icc_ne_top_of_subset Set.sdiff_subset
      have htr := ENNReal.toReal_mono hfin_right hbiUnion_le
      rw [ENNReal.toReal_sum
        (fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)] at htr
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦
        (volume_Ioo_eq_ofReal (Q.strictMono i.castSucc_lt_succ).le).symm)) htr
    have hdiff_real : (volume (Set.Icc (0 : ℝ) 1 \ K_union)).toReal =
        1 - ∑ α ∈ F₀, (volume (cov.K α)).toReal := by
      have hs := volume_sdiff_add_toReal hK_union_meas hK_union_sub
        (volume_Icc_ne_top_of_subset Set.Subset.rfl)
      rw [hK_vol, ENNReal.toReal_sum hK_fin, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one] at hs
      linarith
    have hKD_sum : ∑ α ∈ F₀, (volume (P_n.D α)).toReal =
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal + ∑ α ∈ F₀, (volume (cov.K α)).toReal := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α hα ↦
        (volume_sdiff_add_toReal (cov.K_compact α hα).measurableSet
          (cov.K_sub α hα) (hD_fin α)).symm
    linarith
  have hNotGood_split : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good),
      (Q.pts i.succ - Q.pts i.castSucc) =
      (∑ i ∈ BadSplit, (Q.pts i.succ - Q.pts i.castSucc)) +
        ∑ i ∈ BadEmpty, (Q.pts i.succ - Q.pts i.castSucc) := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [BadSplit, BadEmpty, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hG : i ∈ Good
      · simp [hG]
      · simpa [hG] using em (∃ s ∈ cov.S_W, s ∈ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ))
    · rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨_, _, s, hs, hsI⟩ := Finset.mem_filter.1 h1
      exact (Finset.mem_filter.1 h2).2.2 s hs hsI
  let L_α : (Fin n → ℕ) → ℝ := fun α ↦
    ∑ i ∈ GoodAlpha α, (Q.pts i.succ - Q.pts i.castSucc)
  have hL_upper : ∀ α ∈ F₀, L_α α ≤ (volume (cov.K α)).toReal +
      (volume (cov.W α \ cov.K α)).toReal := by
    intro α hαF
    have hsub_W : (∑ i ∈ GoodAlpha α, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ))) ≤
        volume (cov.W α) := by
      rw [← measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ pairwise_disjoint_pts_Ioo Q hne)
        fun _ _ ↦ measurableSet_Ioo]
      exact measure_mono (Set.iUnion₂_subset fun i hi ↦ (Finset.mem_filter.1 hi).2)
    have hW_fin : volume (cov.W α) ≠ ∞ := volume_Icc_ne_top_of_subset (cov.W_sub_Icc α hαF)
    have hW_split := volume_sdiff_add_toReal (cov.K_compact α hαF).measurableSet
      (cov.W_sup α hαF) hW_fin
    have htr := ENNReal.toReal_mono hW_fin hsub_W
    rw [ENNReal.toReal_sum (fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)] at htr
    have hL_eq : L_α α =
        ∑ i ∈ GoodAlpha α, (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ))).toReal :=
      Finset.sum_congr rfl fun i _ ↦
        (volume_Ioo_eq_ofReal (Q.strictMono i.castSucc_lt_succ).le).symm
    linarith
  have hK_lower : ∀ α ∈ F₀, (volume (cov.K α)).toReal ≤ L_α α +
      ∑ i ∈ BadSplit, (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal := by
    intro α hαF
    have hK_sub_union : cov.K α ⊆
        (⋃ i : Fin Q.size, Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) ∪
          Set.range Q.pts := by
      intro t ht
      rcases Icc_subset_iUnion_Ioo_union_pts Q
          ((cov.K_sub α hαF).trans (P_n.sub_Icc α) ht) with ht' | ht'
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht'
        exact Or.inl (Set.mem_iUnion.2 ⟨i, hi, ht⟩)
      · exact Or.inr ht'
    have hnull_pts : volume (Set.range Q.pts) = 0 := (Set.finite_range Q.pts).measure_zero volume
    have hdisj : Pairwise fun i₁ i₂ : Fin Q.size ↦
        Disjoint (Set.Ioo (Q.pts i₁.castSucc) (Q.pts i₁.succ) ∩ cov.K α)
          (Set.Ioo (Q.pts i₂.castSucc) (Q.pts i₂.succ) ∩ cov.K α) :=
      fun _ _ hne ↦ (pairwise_disjoint_pts_Ioo Q hne).mono
        Set.inter_subset_left Set.inter_subset_left
    have hvol_le : volume (cov.K α) ≤
        ∑ i : Fin Q.size, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) := by
      calc volume (cov.K α)
          ≤ volume ((⋃ i : Fin Q.size, Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) ∪
              Set.range Q.pts) := measure_mono hK_sub_union
        _ ≤ volume (⋃ i : Fin Q.size, Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) +
              volume (Set.range Q.pts) := measure_union_le _ _
        _ = ∑ i : Fin Q.size, volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) := by
            rw [hnull_pts, add_zero, measure_iUnion hdisj fun _ ↦
              measurableSet_Ioo.inter (cov.K_compact α hαF).measurableSet, tsum_fintype]
    have hfin_i : ∀ i : Fin Q.size,
        volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α) ≠ ∞ := fun i ↦
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ hfin_i i) hvol_le
    rw [ENNReal.toReal_sum (fun i _ ↦ hfin_i i)] at htr
    have hother_zero : ∀ i : Fin Q.size, i ∉ GoodAlpha α → i ∉ BadSplit →
        (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal = 0 := by
      intro i hiG hiBS
      by_cases hgood : i ∈ Good
      · obtain ⟨β, hβF, hsub, _⟩ := (Finset.mem_filter.1 hgood).2
        have hne : β ≠ α := fun heq ↦ hiG (Finset.mem_filter.2 ⟨hgood, heq ▸ hsub⟩)
        have hdisjK : Disjoint (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) (cov.K α) :=
          (cov.W_disj β hβF α hαF hne).mono hsub (cov.W_sup α hαF)
        rw [Set.disjoint_iff_inter_eq_empty.1 hdisjK, measure_empty, ENNReal.toReal_zero]
      · have hiBE : i ∈ BadEmpty := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood, fun s hs hsI ↦ ?_⟩
          exact hiBS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood, s, hs, hsI⟩)
        rw [hBadEmpty_null i hiBE α hαF, ENNReal.toReal_zero]
    have hsum_le :
        (∑ i : Fin Q.size, (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal) ≤
          L_α α +
            ∑ i ∈ BadSplit,
              (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal := by
      have hdisj_GB : Disjoint (GoodAlpha α) BadSplit := by
        rw [Finset.disjoint_left]
        intro i hiG hiBS
        exact (Finset.mem_filter.1 hiBS).2.1 (Finset.mem_filter.1 hiG).1
      calc ∑ i : Fin Q.size,
              (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal
          = ∑ i ∈ GoodAlpha α ∪ BadSplit,
              (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal := by
            rw [← Finset.sum_subset (Finset.subset_univ (GoodAlpha α ∪ BadSplit))]
            intro i _ hi_not
            exact hother_zero i (fun h ↦ hi_not (Finset.mem_union_left _ h))
              (fun h ↦ hi_not (Finset.mem_union_right _ h))
        _ = (∑ i ∈ GoodAlpha α,
                (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal) +
              ∑ i ∈ BadSplit,
                (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal :=
            Finset.sum_union hdisj_GB
        _ ≤ L_α α + ∑ i ∈ BadSplit,
                (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal := by
            refine add_le_add ?_ le_rfl
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmono := ENNReal.toReal_mono
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
              (measure_mono (Set.inter_subset_left
                (s := Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) (t := cov.K α)))
            rwa [volume_Ioo_eq_ofReal (Q.strictMono i.castSucc_lt_succ).le] at hmono
    exact htr.trans hsum_le
  have hsum_L_diff : ∑ α ∈ F₀, |L_α α - (volume (P_n.D α)).toReal| ≤
      (cov.S_W.card : ℝ) * Q.mesh +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
        ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal := by
    have hKD_eq : ∀ α ∈ F₀, (volume (P_n.D α)).toReal =
        (volume (cov.K α)).toReal + (volume (P_n.D α \ cov.K α)).toReal := fun α hαF ↦ by
      have hs := volume_sdiff_add_toReal (cov.K_compact α hαF).measurableSet
        (cov.K_sub α hαF) (hD_fin α)
      linarith
    have h_abs : ∀ α ∈ F₀, |L_α α - (volume (P_n.D α)).toReal| ≤
        (volume (cov.W α \ cov.K α)).toReal + (volume (P_n.D α \ cov.K α)).toReal +
          ∑ i ∈ BadSplit,
            (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal := by
      intro α hαF
      have hu := hL_upper α hαF
      have hl := hK_lower α hαF
      have hkd := hKD_eq α hαF
      have hw_nn : 0 ≤ (volume (cov.W α \ cov.K α)).toReal := ENNReal.toReal_nonneg
      have hd_nn : 0 ≤ (volume (P_n.D α \ cov.K α)).toReal := ENNReal.toReal_nonneg
      have hbs_nn : 0 ≤ ∑ i ∈ BadSplit,
          (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have hBad_swap :
        ∑ α ∈ F₀, ∑ i ∈ BadSplit,
          (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal ≤
        (cov.S_W.card : ℝ) * Q.mesh := by
      rw [Finset.sum_comm]
      have hrow : ∀ i ∈ BadSplit,
          ∑ α ∈ F₀, (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal ≤
            Q.pts i.succ - Q.pts i.castSucc := by
        intro i _
        have hdisj : (F₀ : Set (Fin n → ℕ)).PairwiseDisjoint
            fun α ↦ Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α := fun α₁ h1 α₂ h2 hne ↦
          ((cov.W_disj α₁ h1 α₂ h2 hne).mono (cov.W_sup α₁ h1) (cov.W_sup α₂ h2)).mono
            Set.inter_subset_right Set.inter_subset_right
        have hsum_meas : (∑ α ∈ F₀,
            volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)) ≤
            volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ)) := by
          rw [← measure_biUnion_finset hdisj fun α hα ↦
            measurableSet_Ioo.inter (cov.K_compact α hα).measurableSet]
          exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
        have htr := ENNReal.toReal_mono
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hsum_meas
        rw [ENNReal.toReal_sum (fun α _ ↦ ne_top_of_le_ne_top
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_left)),
          volume_Ioo_eq_ofReal (Q.strictMono i.castSucc_lt_succ).le] at htr
        exact htr
      exact (Finset.sum_le_sum hrow).trans hBadSplit_len
    calc ∑ α ∈ F₀, |L_α α - (volume (P_n.D α)).toReal|
        ≤ ∑ α ∈ F₀, ((volume (cov.W α \ cov.K α)).toReal + (volume (P_n.D α \ cov.K α)).toReal +
            ∑ i ∈ BadSplit,
              (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal) :=
          Finset.sum_le_sum h_abs
      _ = (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) +
            (∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal) +
            (∑ α ∈ F₀, ∑ i ∈ BadSplit,
              (volume (Set.Ioo (Q.pts i.castSucc) (Q.pts i.succ) ∩ cov.K α)).toReal) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (cov.S_W.card : ℝ) * Q.mesh +
            ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
            ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal := by linarith
  let remSum : Fin Q.size → E :=
    fun i ↦ ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r)
  have hrem_notGood_bd : ‖∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i‖ ≤
      ((cov.S_W.card : ℝ) * Q.mesh +
        (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal) * M := by
    have hitem : ∀ i : Fin Q.size, ‖remSum i‖ ≤ (Q.pts i.succ - Q.pts i.castSucc) * M := by
      intro i
      calc ‖remSum i‖
          ≤ ∑ r ∈ RemBlock i, ‖(P.pts r.succ - P.pts r.castSucc) • f (P.tag r)‖ :=
            norm_sum_le _ _
        _ = ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) * ‖f (P.tag r)‖ :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (P.sub_pos r).le]
        _ ≤ ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) * M :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (hM (P.tag r) (P.tag_mem_Icc r)) (P.sub_pos r).le
        _ = (∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc)) * M :=
            (Finset.sum_mul _ _ _).symm
        _ = ((1 - lam) * (Q.pts i.succ - Q.pts i.castSucc)) * M := by rw [(hP_sub_split i).2]
        _ ≤ (Q.pts i.succ - Q.pts i.castSucc) * M := by
            gcongr; exact mul_le_of_le_one_left (Q.sub_pos i).le (by linarith)
    calc ‖∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i‖
        ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), ‖remSum i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), (Q.pts i.succ - Q.pts i.castSucc) * M :=
          Finset.sum_le_sum fun i _ ↦ hitem i
      _ = (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), (Q.pts i.succ - Q.pts i.castSucc)) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((cov.S_W.card : ℝ) * Q.mesh +
            (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
            ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal) * M := by
          gcongr; linarith [hNotGood_split, hBadSplit_len, hBadEmpty_len]
  have hrem_good_bd : ∀ α ∈ F₀,
      ‖(∑ i ∈ GoodAlpha α, remSum i) - ((1 - lam) * L_α α) • P_n.val α‖ ≤
        (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦
            0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)),
          (P.pts r.succ - P.pts r.castSucc)) * ((1 / 2 : ℝ) ^ n * (M + 1)) +
        (volume (cov.W α \ cov.K α)).toReal * (M + 3 * (M + 1)) := by
    intro α hαF
    have hsum_L : ((1 - lam) * L_α α) • P_n.val α =
        ∑ i ∈ GoodAlpha α, ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • P_n.val α := by
      dsimp [L_α]
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, (hP_sub_split i).2]
    rw [hsum_L, ← Finset.sum_sub_distrib]
    have hsplit_i : ∀ i ∈ GoodAlpha α,
        remSum i - ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • P_n.val α =
          ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • (f (P.tag r) - P_n.val α) := by
      intro i _
      dsimp [remSum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
    let isGoodR : Fin P.size → Prop :=
      fun r ↦ 0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)
    have hnorm_sum_i :
        ‖∑ i ∈ GoodAlpha α,
            (remSum i - ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • P_n.val α)‖ ≤
          (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter isGoodR,
            (P.pts r.succ - P.pts r.castSucc) * ((1 / 2 : ℝ) ^ n * (M + 1))) +
          (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦ ¬ isGoodR r),
            (P.pts r.succ - P.pts r.castSucc) * (M + 3 * (M + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [hsplit_i i hi, ← Finset.sum_filter_add_sum_filter_not (RemBlock i) isGoodR]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
        ((norm_sum_le _ _).trans ?_))
      · refine Finset.sum_le_sum fun r hr ↦ ?_
        obtain ⟨hr_rem, hr_pos⟩ := Finset.mem_filter.1 hr
        rw [norm_smul, Real.norm_of_nonneg (P.sub_pos r).le]
        refine mul_le_mul_of_nonneg_left ?_ (P.sub_pos r).le
        have hr_sub : Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ⊆ cov.W α := by
          obtain ⟨hr_lo, hr_hi⟩ := (TaggedPartition.mem_subBlock_iff P Q).1
            (Finset.mem_filter.1 hr_rem).1
          exact (Set.Ioo_subset_Ioo hr_lo hr_hi).trans (Finset.mem_filter.1 hi).2
        rw [hRemTag i hr_rem]
        exact hremTag_close _ _ α (P.strictMono r.castSucc_lt_succ) hαF hr_sub hr_pos
      · refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (P.sub_pos r).le]
        refine mul_le_mul_of_nonneg_left ?_ (P.sub_pos r).le
        have hf_bd : ‖f (P.tag r)‖ ≤ M := hM (P.tag r) (P.tag_mem_Icc r)
        have hval_bd : ‖P_n.val α‖ ≤ 3 * (M + 1) := by
          refine (norm_measurablePartitionSeq_val_le f hM n α).trans ?_
          have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
          nlinarith
        exact (norm_sub_le _ _).trans (add_le_add hf_bd hval_bd)
    have hbad_r_len :
        (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦ ¬ isGoodR r),
          (P.pts r.succ - P.pts r.castSucc)) ≤ (volume (cov.W α \ cov.K α)).toReal := by
      let BadR : Finset (Fin P.size) :=
        (GoodAlpha α).biUnion fun i ↦ (RemBlock i).filter (fun r ↦ ¬ isGoodR r)
      have hdisj_i : (GoodAlpha α : Set (Fin Q.size)).PairwiseDisjoint
          fun i ↦ (RemBlock i).filter (fun r ↦ ¬ isGoodR r) := fun i₁ _ i₂ _ hne ↦
        (P.subBlock_pairwiseDisjoint Q hne).mono
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have hsum_eq :
          (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦ ¬ isGoodR r),
            (P.pts r.succ - P.pts r.castSucc)) =
          ∑ r ∈ BadR, (P.pts r.succ - P.pts r.castSucc) :=
        (Finset.sum_biUnion hdisj_i).symm
      have hsub_W : ∀ r ∈ BadR,
          Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ⊆ cov.W α := by
        intro r hr
        obtain ⟨i, hi, hr_f⟩ := Finset.mem_biUnion.1 hr
        obtain ⟨hr_lo, hr_hi⟩ := (TaggedPartition.mem_subBlock_iff P Q).1
          (Finset.mem_filter.1 (Finset.mem_filter.1 hr_f).1).1
        exact (Set.Ioo_subset_Ioo hr_lo hr_hi).trans (Finset.mem_filter.1 hi).2
      have hnull_r : ∀ r ∈ BadR,
          volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ)) =
            volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) \ cov.K α) := by
        intro r hr
        obtain ⟨_, _, hr_f⟩ := Finset.mem_biUnion.1 hr
        have hnot : ¬ 0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α) :=
          (Finset.mem_filter.1 hr_f).2
        rw [not_lt, nonpos_iff_eq_zero] at hnot
        have hinter : Set.Ioo (P.pts r.castSucc) (P.pts r.succ) \ cov.K α =
            Set.Ioo (P.pts r.castSucc) (P.pts r.succ) \
              (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α) := by
          ext x; simp
        rw [hinter]
        exact (measure_sdiff_null hnot).symm
      have hvol_le : (∑ r ∈ BadR, volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ))) ≤
          volume (cov.W α \ cov.K α) := by
        calc ∑ r ∈ BadR, volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ))
            = ∑ r ∈ BadR, volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) \ cov.K α) :=
              Finset.sum_congr rfl fun r hr ↦ hnull_r r hr
          _ = volume (⋃ r ∈ BadR, (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) \ cov.K α)) := by
              rw [← measure_biUnion_finset
                (fun r₁ _ r₂ _ hne ↦ (pairwise_disjoint_pts_Ioo P hne).mono
                  Set.sdiff_subset Set.sdiff_subset)
                fun _ _ ↦ measurableSet_Ioo.diff (cov.K_compact α hαF).measurableSet]
          _ ≤ volume (cov.W α \ cov.K α) :=
              measure_mono
                (Set.iUnion₂_subset fun r hr ↦ Set.sdiff_subset_sdiff_left (hsub_W r hr))
      have hW_fin : volume (cov.W α \ cov.K α) ≠ ∞ :=
        volume_Icc_ne_top_of_subset (Set.sdiff_subset.trans (cov.W_sub_Icc α hαF))
      have htr := ENNReal.toReal_mono hW_fin hvol_le
      rw [ENNReal.toReal_sum
        (fun r _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)] at htr
      rw [hsum_eq]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦
        (volume_Ioo_eq_ofReal (P.strictMono r.castSucc_lt_succ).le).symm)) htr
    calc ‖∑ i ∈ GoodAlpha α,
            (remSum i - ∑ r ∈ RemBlock i, (P.pts r.succ - P.pts r.castSucc) • P_n.val α)‖
        ≤ (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter isGoodR,
            (P.pts r.succ - P.pts r.castSucc) * ((1 / 2 : ℝ) ^ n * (M + 1))) +
          (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦ ¬ isGoodR r),
            (P.pts r.succ - P.pts r.castSucc) * (M + 3 * (M + 1))) := hnorm_sum_i
      _ = (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter isGoodR,
              (P.pts r.succ - P.pts r.castSucc)) * ((1 / 2 : ℝ) ^ n * (M + 1)) +
            (∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦ ¬ isGoodR r),
              (P.pts r.succ - P.pts r.castSucc)) * (M + 3 * (M + 1)) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ _ := by gcongr
  have hgood_len_le_one :
      (∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦
          0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)),
        (P.pts r.succ - P.pts r.castSucc)) ≤ 1 := by
    calc ∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦
            0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)),
          (P.pts r.succ - P.pts r.castSucc)
        ≤ ∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, ∑ r ∈ P.subBlock Q i,
            (P.pts r.succ - P.pts r.castSucc) := by
          refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun r _ _ ↦ (P.sub_pos r).le
      _ = ∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, (Q.pts i.succ - Q.pts i.castSucc) := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          exact TaggedPartition.sum_subBlock_length P Q hP_Q i
      _ = ∑ i ∈ Good, (Q.pts i.succ - Q.pts i.castSucc) := by
          rw [← hGood_biUnion]
          exact (Finset.sum_biUnion hGoodAlpha_disj).symm
      _ ≤ ∑ i : Fin Q.size, (Q.pts i.succ - Q.pts i.castSucc) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (Q.sub_pos i).le
      _ = 1 := Q.sum_sub_eq_one
  have hsplit_rem :
      (∑ i : Fin Q.size, remSum i) =
        (∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i := by
    rw [← Finset.sum_biUnion hGoodAlpha_disj, hGood_biUnion]
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ Good) remSum).symm
    simpa [Finset.filter_mem_eq_inter] using h
  have hL_diff_val :
      ‖∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α -
          (1 - lam) • ∑ α ∈ F₀, (volume (P_n.D α)).toReal • P_n.val α‖ ≤
        ((cov.S_W.card : ℝ) * Q.mesh +
          ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
          ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (3 * (M + 1)) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ α ∈ F₀, (((1 - lam) * L_α α) • P_n.val α -
            (1 - lam) • ((volume (P_n.D α)).toReal • P_n.val α))‖
        ≤ ∑ α ∈ F₀, ‖((1 - lam) * (L_α α - (volume (P_n.D α)).toReal)) • P_n.val α‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
          have hsc : ((1 - lam) * L_α α) • P_n.val α -
              (1 - lam) • ((volume (P_n.D α)).toReal • P_n.val α) =
              ((1 - lam) * (L_α α - (volume (P_n.D α)).toReal)) • P_n.val α := by
            rw [smul_smul, ← sub_smul]
            congr 1
            ring
          rw [hsc]
      _ ≤ ∑ α ∈ F₀, |L_α α - (volume (P_n.D α)).toReal| * (3 * (M + 1)) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hlam1)]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          · refine (norm_measurablePartitionSeq_val_le f hM n α).trans ?_
            have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
            nlinarith
      _ = (∑ α ∈ F₀, |L_α α - (volume (P_n.D α)).toReal|) * (3 * (M + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by gcongr
  have hGood_tot :
      ‖(∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) -
          ∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α‖ ≤
        (1 / 2 : ℝ) ^ n * (M + 1) +
        (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (M + 3 * (M + 1)) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ α ∈ F₀, ((∑ i ∈ GoodAlpha α, remSum i) - ((1 - lam) * L_α α) • P_n.val α)‖
        ≤ ∑ α ∈ F₀, ‖(∑ i ∈ GoodAlpha α, remSum i) - ((1 - lam) * L_α α) • P_n.val α‖ :=
          norm_sum_le _ _
      _ ≤ ∑ α ∈ F₀, ((∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦
              0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)),
            (P.pts r.succ - P.pts r.castSucc)) * ((1 / 2 : ℝ) ^ n * (M + 1)) +
          (volume (cov.W α \ cov.K α)).toReal * (M + 3 * (M + 1))) :=
          Finset.sum_le_sum hrem_good_bd
      _ = (∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, ∑ r ∈ (RemBlock i).filter (fun r ↦
              0 < volume (Set.Ioo (P.pts r.castSucc) (P.pts r.succ) ∩ cov.K α)),
            (P.pts r.succ - P.pts r.castSucc)) * ((1 / 2 : ℝ) ^ n * (M + 1)) +
          (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (M + 3 * (M + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * ((1 / 2 : ℝ) ^ n * (M + 1)) +
            (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (M + 3 * (M + 1)) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ n * (M + 1) +
            (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (M + 3 * (M + 1)) := by rw [one_mul]
  refine ⟨P, hP_mesh, ?_⟩
  let gLimVal : E := ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t
  let gStepVal : E := ∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t
  let approxSum : E := ∑ α ∈ F₀, (volume (P_n.D α)).toReal • P_n.val α
  have hid : eval f P - (lam • eval f Q + (1 - lam) • gLimVal) =
      ((∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i) +
        ((∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) -
          ∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α)) +
      ((∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α - (1 - lam) • approxSum) +
        ((1 - lam) • (approxSum - gStepVal) + (1 - lam) • (gStepVal - gLimVal))) := by
    rw [sub_add_eq_sub_sub, hP_eval_split, hsplit_rem]
    simp only [smul_sub]
    abel
  have h1mlam : ‖(1 - lam) • (approxSum - gStepVal)‖ ≤ ‖approxSum - gStepVal‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h1mlam2 : ‖(1 - lam) • (gStepVal - gLimVal)‖ ≤ ‖gStepVal - gLimVal‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hnorm_tot : ‖eval f P - (lam • eval f Q + (1 - lam) • gLimVal)‖ ≤
      ‖∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i‖ +
      ‖(∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) -
        ∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α‖ +
      ‖∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α - (1 - lam) • approxSum‖ +
      ‖approxSum - gStepVal‖ + ‖gStepVal - gLimVal‖ := by
    rw [hid]
    have ha := norm_add_le
      ((∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i) +
        ((∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) -
          ∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α))
      ((∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α - (1 - lam) • approxSum) +
        ((1 - lam) • (approxSum - gStepVal) + (1 - lam) • (gStepVal - gLimVal)))
    have hb := norm_add_le (∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ Good), remSum i)
      ((∑ α ∈ F₀, ∑ i ∈ GoodAlpha α, remSum i) -
        ∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α)
    have hc := norm_add_le
      (∑ α ∈ F₀, ((1 - lam) * L_α α) • P_n.val α - (1 - lam) • approxSum)
      ((1 - lam) • (approxSum - gStepVal) + (1 - lam) • (gStepVal - gLimVal))
    have hd := norm_add_le ((1 - lam) • (approxSum - gStepVal)) ((1 - lam) • (gStepVal - gLimVal))
    linarith
  have hsum_comb :
      ((cov.S_W.card : ℝ) * Q.mesh +
        (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal) * M +
      ((1 / 2 : ℝ) ^ n * (M + 1) +
        (∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (M + 3 * (M + 1))) +
      ((cov.S_W.card : ℝ) * Q.mesh +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
        ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (3 * (M + 1)) ≤
      ((cov.S_W.card : ℝ) * Q.mesh +
        (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
        ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * (8 * M + 8) +
      (1 / 2 : ℝ) ^ n * (M + 1) := by
    have hnn1 : 0 ≤ (cov.S_W.card : ℝ) * Q.mesh := mul_nonneg (Nat.cast_nonneg _) Q.mesh_pos.le
    have hnn2 : 0 ≤ 1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal := by
      have hsub_le : (∑ α ∈ F₀, volume (P_n.D α)) ≤ volume (Set.Icc (0 : ℝ) 1) := by
        rw [← measure_biUnion_finset (fun α₁ _ α₂ _ hne ↦ P_n.disj hne)
          fun α _ ↦ P_n.meas α]
        exact measure_mono (Set.iUnion₂_subset fun α _ ↦ P_n.sub_Icc α)
      have htr := ENNReal.toReal_mono (volume_Icc_ne_top_of_subset Set.Subset.rfl) hsub_le
      rw [ENNReal.toReal_sum (fun α _ ↦ hD_fin α), Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one] at htr
      linarith
    have hnn3 : 0 ≤ ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hnn4 : 0 ≤ ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    nlinarith
  linarith

private lemma exists_uniform_partition_mesh_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : TaggedPartition, Q.mesh < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨{
    size := N + 1
    size_pos := Nat.succ_pos N
    pts := fun j ↦ (j.val : ℝ) / ((N : ℝ) + 1)
    pts_zero := by simp
    pts_last := by
      rw [Fin.val_last]
      push_cast
      exact div_self (by positivity)
    strictMono := fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity)
    tag := fun i ↦ (i.val : ℝ) / ((N : ℝ) + 1)
    tag_mem := fun i ↦ ⟨le_rfl,
      div_le_div_of_nonneg_right (Nat.cast_le.2 i.castSucc_lt_succ.le) (by positivity)⟩ }, ?_⟩
  rw [TaggedPartition.mesh_lt_iff]
  intro i
  change ((i.succ.val : ℝ) / ((N : ℝ) + 1)) - ((i.castSucc.val : ℝ) / ((N : ℝ) + 1)) < δ
  have hlen : ((i.succ.val : ℝ) / ((N : ℝ) + 1)) - ((i.castSucc.val : ℝ) / ((N : ℝ) + 1)) =
      1 / ((N : ℝ) + 1) := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rwa [hlen]

private lemma exists_covering_params {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E]
    (f : ℝ → E) {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (F₀ : Finset (Fin n → ℕ))
      (_ : CoveringData n (measurablePartitionSeq f hM n) F₀) (δ_Q : ℝ), 0 < δ_Q ∧
      ∀ (Q : TaggedPartition) {lam : ℝ}, Q.mesh < δ_Q → 0 ≤ lam → lam ≤ 1 →
        ∃ P : TaggedPartition, P.mesh ≤ Q.mesh ∧
          ‖eval f P - (lam • eval f Q + (1 - lam) • ∫ t in Set.Icc (0 : ℝ) 1,
            measurableSelectionLimit f hM t)‖ < η := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let c₀ : ℝ := 8 * M + 8
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : 0 < 16 * (M + 1)))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hn_bd1 : (1 / 2 : ℝ) ^ n * (M + 1) < η / 16 := by
    have := mul_lt_mul_of_pos_right hn (by positivity : 0 < M + 1)
    have hdiv : η / (16 * (M + 1)) * (M + 1) = η / 16 := by field_simp
    linarith
  have hn_bd2 : 3 * (M + 1) * (1 / 2 : ℝ) ^ n < η / 4 := by
    have := mul_lt_mul_of_pos_left hn (by positivity : 0 < 3 * (M + 1))
    have hdiv : 3 * (M + 1) * (η / (16 * (M + 1))) = 3 * η / 16 := by field_simp
    linarith
  let P_n := measurablePartitionSeq f hM n
  let ε_tail : ℝ := η / (16 * c₀)
  have hε_tail : 0 < ε_tail := by positivity
  have hvol_ev := Metric.tendsto_nhds.1 (hasSum_volume_measurablePartitionSeq f hM n) ε_tail hε_tail
  have hint_ev :=
    Metric.tendsto_nhds.1 (hasSum_integral_piecewiseApprox f hM n) (η / 8) (by positivity)
  obtain ⟨F₀, hF₀_vol, hF₀_int⟩ := (hvol_ev.and hint_ev).exists
  have hvol_sub : 1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal < ε_tail := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hF₀_vol
    linarith [hF₀_vol.2]
  obtain ⟨cov, hDK_lt, hWK_lt⟩ := exists_covering_of_measPart n P_n F₀ hε_tail
  let δ_Q : ℝ := ε_tail / ((cov.S_W.card : ℝ) + 1)
  have hδ_Q : 0 < δ_Q := by positivity
  refine ⟨n, F₀, cov, δ_Q, hδ_Q, fun Q lam hQ_mesh hlam0 hlam1 ↦ ?_⟩
  obtain ⟨P, hP_mesh, hP_bd⟩ := exists_partition_approx_of_covering hM F₀ cov Q hlam0 hlam1
  have hSW_lt : (cov.S_W.card : ℝ) * Q.mesh < ε_tail := by
    have hlt : (cov.S_W.card : ℝ) * Q.mesh ≤ (cov.S_W.card : ℝ) * δ_Q :=
      mul_le_mul_of_nonneg_left hQ_mesh.le (Nat.cast_nonneg _)
    have hlt2 : (cov.S_W.card : ℝ) * δ_Q < ε_tail := by
      dsimp [δ_Q]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hlt.trans_lt hlt2
  have hpart1 :
      ((cov.S_W.card : ℝ) * Q.mesh +
        (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
        ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
        ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * c₀ < η / 4 := by
    have hsum4 :
        (cov.S_W.card : ℝ) * Q.mesh +
          (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
          ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
          ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal < 4 * ε_tail := by
      linarith
    calc _ < (4 * ε_tail) * c₀ := mul_lt_mul_of_pos_right hsum4 hc₀
      _ = η / 4 := by dsimp [ε_tail]; field_simp; norm_num
  have hstep_lim :
      ‖(∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t) -
        ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t‖ < η / 4 :=
    (norm_integral_piecewiseApprox_sub_limit_le f hM n).trans_lt hn_bd2
  refine ⟨P, hP_mesh, hP_bd.trans_lt ?_⟩
  rw [dist_eq_norm] at hF₀_int
  change ((cov.S_W.card : ℝ) * Q.mesh +
    (1 - ∑ α ∈ F₀, (volume (P_n.D α)).toReal) +
    ∑ α ∈ F₀, (volume (P_n.D α \ cov.K α)).toReal +
    ∑ α ∈ F₀, (volume (cov.W α \ cov.K α)).toReal) * c₀ +
    (1 / 2 : ℝ) ^ n * (M + 1) +
    ‖(∑ α ∈ F₀, (volume (P_n.D α)).toReal • P_n.val α) -
      ∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t‖ +
    ‖(∫ t in Set.Icc (0 : ℝ) 1, piecewiseApprox f hM n t) -
      ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t‖ < η
  linarith

/-- **Kadets' star-shapedness theorem.** For any bounded function `f : ℝ → E` on `[0, 1]` taking
values in a separable real Banach space `E`, `PaperLib.RiemannSum.limitSet f` is star-convex
about some point `x₀ ∈ PaperLib.RiemannSum.limitSet f`. -/
theorem exists_starConvex_limitSet_of_separableSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ∃ x₀ ∈ limitSet f, StarConvex ℝ x₀ (limitSet f) := by
  let x₀ : E := ∫ t in Set.Icc (0 : ℝ) 1, measurableSelectionLimit f hM t
  have hx₀_mem : x₀ ∈ limitSet f := by
    refine mem_limitSet_iff_forall_pos.2 fun ε hε ↦ ?_
    obtain ⟨n, F₀, _, δ_Q, hδ_Q, happrox⟩ := exists_covering_params f hM hε
    obtain ⟨Q, hQ_mesh⟩ := exists_uniform_partition_mesh_lt (lt_min hδ_Q hε)
    obtain ⟨P, hP_mesh, hP_bd⟩ := happrox Q (hQ_mesh.trans_le (min_le_left _ _)) le_rfl zero_le_one
    refine ⟨P, hP_mesh.trans_lt (hQ_mesh.trans_le (min_le_right _ _)), ?_⟩
    simpa [x₀] using hP_bd
  refine ⟨x₀, hx₀_mem, fun x hx a b ha hb hab ↦ ?_⟩
  refine mem_limitSet_iff_forall_pos.2 fun ε hε ↦ ?_
  have hb1 : b ≤ 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  obtain ⟨n, F₀, _, δ_Q, hδ_Q, happrox⟩ := exists_covering_params f hM (half_pos hε)
  obtain ⟨Q, hQ_mesh, hQ_eval⟩ :=
    mem_limitSet_iff_forall_pos.1 hx (min δ_Q (ε / 2)) (lt_min hδ_Q (half_pos hε))
  obtain ⟨P, hP_mesh, hP_bd⟩ := happrox Q (hQ_mesh.trans_le (min_le_left _ _)) hb hb1
  refine ⟨P, hP_mesh.trans_lt ((hQ_mesh.trans_le (min_le_right _ _)).trans (half_lt_self hε)), ?_⟩
  have hQ_eval' : ‖eval f Q - x‖ < ε / 2 := hQ_eval.trans_le (min_le_right _ _)
  have hid : eval f P - (a • x₀ + b • x) =
      (eval f P - (b • eval f Q + (1 - b) • x₀)) + b • (eval f Q - x) := by
    rw [ha_eq, smul_sub]
    abel
  have hb_err : ‖b • (eval f Q - x)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hb]
    calc b * ‖eval f Q - x‖ ≤ 1 * (ε / 2) := mul_le_mul hb1 hQ_eval'.le (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  rw [hid]
  calc ‖(eval f P - (b • eval f Q + (1 - b) • x₀)) + b • (eval f Q - x)‖
      ≤ ‖eval f P - (b • eval f Q + (1 - b) • x₀)‖ + ‖b • (eval f Q - x)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hP_bd hb_err
    _ = ε := add_halves ε

/-- Every bounded function `f : ℝ → E` on `[0, 1]` taking values in a separable real Banach space
`E` has nonempty Riemann sum limit set `PaperLib.RiemannSum.limitSet f`. -/
theorem nonempty_limitSet_of_separableSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    (limitSet f).Nonempty :=
  let ⟨x₀, hx₀, _⟩ := exists_starConvex_limitSet_of_separableSpace hM
  ⟨x₀, hx₀⟩

end StarConvexSeparable

end PaperLib.RiemannSum

end
