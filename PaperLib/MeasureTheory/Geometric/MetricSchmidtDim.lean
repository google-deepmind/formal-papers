module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.MetricSchmidtGame

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure

/-! # Hausdorff Dimension of Schmidt Winning Sets on Ahlfors Regular Spaces

Formalization of the metric $N$-ary disjoint ball-tree Mass Distribution Theorem and the
local and global Hausdorff dimension theorem for Schmidt winning sets on Ahlfors $s$-regular
complete metric spaces.

## Main declarations

- `MetricSchmidtGame.ofReal_le_dimH_of_ballTree`
- `MetricSchmidtGame.IsAlphaWinning.ofReal_le_dimH_inter_closedBall_of_isAhlforsRegularUpTo`
- `MetricSchmidtGame.IsWinning.dimH_inter_closedBall_eq_of_isAhlforsRegularUpTo`
- `MetricSchmidtGame.IsWinning.dimH_inter_isOpen_eq_of_isAhlforsRegularUpTo`
- `MetricSchmidtGame.IsWinning.dimH_eq_of_isAhlforsRegularUpTo`

## References

* David Lambert, David Simmons, Jiajie Zheng, *McMullen's game for equicontinuously-twisted
  badly approximable points in continued fractions and beta expansions*, arXiv:2512.04236 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MetricSchmidtGame

/-! ### Metric $N$-ary ball-tree Mass Distribution Theorem and Ahlfors $s$-regularity -/

section BallTreeMassDistribution

private lemma ballTree_subset_prefix {X : Type*} [MetricSpace X] {N : ℕ}
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    {j k : ℕ} (hjk : j ≤ k) (w : Fin k → Fin N) :
    (B k w).toSet ⊆ (B j (fun i : Fin j ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩)).toSet := by
  induction k, hjk using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hm ih =>
    let w' : Fin m → Fin N := fun i ↦ w i.castSucc
    have hsnoc : Fin.snoc w' (w (Fin.last m)) = w := by
      ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [w']
    exact (hsnoc ▸ hnest m w' (w (Fin.last m))).trans (ih w')

private lemma ballTree_pairwise_disjoint {X : Type*} [MetricSpace X] {N : ℕ}
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hdisj : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (B (k + 1) (Fin.snoc w j₁)).toSet (B (k + 1) (Fin.snoc w j₂)).toSet) (k : ℕ) :
    Pairwise (fun w₁ w₂ : Fin k → Fin N ↦ Disjoint (B k w₁).toSet (B k w₂).toSet) := by
  classical
  intro w₁ w₂ hne
  have hex : ∃ m : ℕ, ∃ hm : m < k, w₁ ⟨m, hm⟩ ≠ w₂ ⟨m, hm⟩ := by
    by_contra h; push Not at h; exact hne (funext fun i ↦ h i.val i.isLt)
  let m := Nat.find hex; obtain ⟨hm, hdiff⟩ := Nat.find_spec hex
  have hagree : ∀ i : Fin m, w₁ ⟨i.val, lt_trans i.isLt hm⟩ = w₂ ⟨i.val, lt_trans i.isLt hm⟩ :=
    fun i ↦ by by_contra h; exact Nat.find_min hex i.isLt ⟨lt_trans i.isLt hm, h⟩
  let u : Fin m → Fin N := fun i ↦ w₁ ⟨i.val, lt_trans i.isLt hm⟩
  have h1 : (fun i : Fin (m + 1) ↦ w₁ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
      Fin.snoc u (w₁ ⟨m, hm⟩) := by
    ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [u]
  have h2 : (fun i : Fin (m + 1) ↦ w₂ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
      Fin.snoc u (w₂ ⟨m, hm⟩) := by
    ext i; cases i using Fin.lastCases with | last => simp | cast r => simp [u, hagree r]
  exact (hdisj m u (w₁ ⟨m, hm⟩) (w₂ ⟨m, hm⟩) hdiff).mono
    (h1 ▸ ballTree_subset_prefix B hnest hm w₁) (h2 ▸ ballTree_subset_prefix B hnest hm w₂)

private lemma ballTree_card_inter_closedBall_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    {N : ℕ} {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hr₀ : 0 < r₀)
    (h3r₀ : ENNReal.ofReal (3 * r₀) < R₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hdisj_k : ∀ k, Pairwise (fun w₁ w₂ : Fin k → Fin N ↦
      Disjoint (B k w₁).toSet (B k w₂).toSet))
    (k : ℕ) (z : X) {ρ : ℝ} (hρ : ρ ≤ r ^ k * r₀)
    (S : Finset (Fin k → Fin N))
    (hS : ∀ w ∈ S, ((B k w).toSet ∩ Metric.closedBall z ρ).Nonempty) :
    (S.card : ℝ) ≤ (c₂ / c₁) * 3 ^ s := by
  set R : ℝ := r ^ k * r₀
  have hR_pos : 0 < R := mul_pos (pow_pos hr0 k) hr₀
  have hR_le : R ≤ r₀ := mul_le_of_le_one_left hr₀.le (pow_le_one₀ hr0.le hr1)
  have hR_lt : ENNReal.ofReal R < R₀ := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h3r₀
  have h3R_lt : ENNReal.ofReal (3 * R) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h3r₀
  have hsub_big : ∀ w ∈ S, (B k w).toSet ⊆ Metric.closedBall z (3 * R) := fun w hw x hx ↦ by
    obtain ⟨y, hyB, hyz⟩ := hS w hw
    rw [ClosedBall.mem_toSet_iff, hrad] at hx hyB; rw [Metric.mem_closedBall] at hyz ⊢
    have h1 := dist_triangle x (B k w).center y; rw [dist_comm (B k w).center y] at h1
    linarith [dist_triangle x y z]
  have hlow : ∀ w : Fin k → Fin N, ENNReal.ofReal (c₁ * R ^ s) ≤ μ (B k w).toSet := fun w ↦ by
    have h := hμ.le_measure_inter_closedBall (Set.mem_univ (B k w).center) hR_pos hR_lt
    rwa [Set.univ_inter, show Metric.closedBall (B k w).center R = (B k w).toSet by
      rw [ClosedBall.toSet_def, hrad]] at h
  have hup : μ (Metric.closedBall z (3 * R)) ≤ ENNReal.ofReal (c₂ * (3 * R) ^ s) := by
    have h := hμ.measure_inter_closedBall_le (Set.mem_univ z) (by positivity) h3R_lt
    rwa [Set.univ_inter] at h
  have hineq : (S.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * R ^ s) ≤ ENNReal.ofReal (c₂ * (3 * R) ^ s) :=
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * R ^ s)
        = ∑ _w ∈ S, ENNReal.ofReal (c₁ * R ^ s) := by simp
      _ ≤ ∑ w ∈ S, μ (B k w).toSet := Finset.sum_le_sum fun w _ ↦ hlow w
      _ = μ (⋃ w ∈ S, (B k w).toSet) :=
          (measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hdisj_k k hne)
            (fun w _ ↦ (B k w).isClosed_toSet.measurableSet)).symm
      _ ≤ μ (Metric.closedBall z (3 * R)) := measure_mono (Set.iUnion₂_subset hsub_big)
      _ ≤ ENNReal.ofReal (c₂ * (3 * R) ^ s) := hup
  have hup_nn : 0 ≤ c₂ * (3 * R) ^ s := mul_nonneg hμ.c₂_pos.le (Real.rpow_nonneg (by linarith) s)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hup_nn, Real.mul_rpow (by norm_num) hR_pos.le] at hineq
  have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR_pos s
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ.c₁_pos]
  calc (S.card : ℝ) * c₁ = ((S.card : ℝ) * (c₁ * R ^ s)) / R ^ s := by field_simp [hRs_pos.ne']
    _ ≤ (c₂ * (3 ^ s * R ^ s)) / R ^ s := div_le_div_of_nonneg_right hineq hRs_pos.le
    _ = c₂ * 3 ^ s := by field_simp [hRs_pos.ne']

private lemma ballTree_branch_existsUnique {X : Type*} [MetricSpace X] [CompleteSpace X]
    {N : ℕ} {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet) (ω : ℕ → Fin N) :
    ∃! x : X, x ∈ ⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet := by
  have htend : Tendsto (fun k : ℕ ↦ 2 * (r ^ k * r₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀).const_mul 2
  have hcenter_mem : ∀ {j k : ℕ} (hjk : j ≤ k),
      (B k (fun i : Fin k ↦ ω i.val)).center ∈ (B j (fun i : Fin j ↦ ω i.val)).toSet := by
    intro j k hjk
    have hsub := ballTree_subset_prefix B hnest hjk (fun i : Fin k ↦ ω i.val)
    have hcmem : (B k (fun i : Fin k ↦ ω i.val)).center ∈
        (B k (fun i : Fin k ↦ ω i.val)).toSet := by
      rw [ClosedBall.mem_toSet_iff, dist_self, hrad]; positivity
    exact hsub hcmem
  have hcauchy : CauchySeq (fun k ↦ (B k (fun i : Fin k ↦ ω i.val)).center) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨n, fun p hp q hq ↦ ?_⟩
    have hp_mem := ClosedBall.mem_toSet_iff.mp (hcenter_mem hp)
    have hq_mem := ClosedBall.mem_toSet_iff.mp (hcenter_mem hq)
    rw [hrad] at hp_mem hq_mem
    have htri := dist_triangle (B p (fun i : Fin p ↦ ω i.val)).center
      (B n (fun i : Fin n ↦ ω i.val)).center (B q (fun i : Fin q ↦ ω i.val)).center
    rw [dist_comm (B n (fun i : Fin n ↦ ω i.val)).center
      (B q (fun i : Fin q ↦ ω i.val)).center] at htri
    linarith
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  have hx_iInter : x ∈ ⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet := by
    refine Set.mem_iInter.mpr fun k ↦ (B k _).isClosed_toSet.mem_of_tendsto hx ?_
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    exact hcenter_mem hm
  refine ⟨x, hx_iInter, fun y hy ↦ ?_⟩
  refine dist_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_) dist_nonneg)
  have hxk := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx_iInter k)
  have hyk := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hy k); rw [hrad] at hxk hyk
  have htri := dist_triangle y (B k (fun i : Fin k ↦ ω i.val)).center x
  rw [dist_comm (B k _).center x] at htri; linarith

private lemma ballTree_continuous_limit {X : Type*} [MetricSpace X] {N : ℕ} {r r₀ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (π : (ℕ → Fin N) → X)
    (hπ_mem : ∀ (ω : ℕ → Fin N) (k : ℕ), π ω ∈ (B k (fun i : Fin k ↦ ω i.val)).toSet) :
    Continuous π := by
  rw [continuous_iff_continuousAt]; intro ω₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ 2 * (r ^ k * r₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀).const_mul 2
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let U : Set (ℕ → Fin N) := Set.pi (Finset.range k : Set ℕ) fun i ↦ {ω₀ i}
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨U, (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).mem_nhds
      (fun _ _ ↦ rfl), fun ω hω ↦ ?_⟩
  have hpref : (fun i : Fin k ↦ ω i.val) = fun i : Fin k ↦ ω₀ i.val :=
    funext fun i ↦ hω i.val (Finset.mem_range.mpr i.isLt)
  have h1 := ClosedBall.mem_toSet_iff.mp (hpref ▸ hπ_mem ω k)
  have h2 := ClosedBall.mem_toSet_iff.mp (hπ_mem ω₀ k); rw [hrad] at h1 h2
  have htri := dist_triangle (π ω) (B k (fun i : Fin k ↦ ω₀ i.val)).center (π ω₀)
  rw [dist_comm (B k _).center (π ω₀)] at htri; linarith

/-- **Reusable Metric $N$-ary Disjoint Ball-Tree Mass Distribution Theorem**: on a complete
metric space carrying an Ahlfors $s$-regular measure $\mu$ on `Set.univ` up to scale $R_0$,
given a nested $N$-ary tree (`N ≥ 2`) of closed balls with radii $r^k r_0$ ($0 < r < 1$,
$0 < 3 r_0 < R_0$) whose sibling balls at every node are pairwise disjoint, if every infinite
branch intersection lies in $E$, then $\log N / \log(r^{-1}) \le \dim_{\mathrm{H}} E$. -/
theorem ofReal_le_dimH_of_ballTree {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    {N : ℕ} (hN : 2 ≤ N) {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr₀ : 0 < r₀)
    (h3r₀ : ENNReal.ofReal (3 * r₀) < R₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hdisj : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (B (k + 1) (Fin.snoc w j₁)).toSet (B (k + 1) (Fin.snoc w j₂)).toSet)
    {E : Set X}
    (hlim : ∀ ω : ℕ → Fin N, (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet) ⊆ E) :
    ENNReal.ofReal (Real.log N / Real.log r⁻¹) ≤ dimH E := by
  classical
  have hN_pos : (0 : ℕ) < N := lt_of_lt_of_le (by decide) hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hN
  have hN_rpos : (0 : ℝ) < N := zero_lt_one.trans hN_gt1
  set t : ℝ := Real.log N / Real.log r⁻¹
  have ht_pos : 0 < t := div_pos (Real.log_pos hN_gt1) (Real.log_pos ((one_lt_inv₀ hr0).mpr hr1))
  have hrt_eq : r ^ t = (N : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hr0]
    have hlogr_ne : Real.log r ≠ 0 := by
      have := Real.log_pos ((one_lt_inv₀ hr0).mpr hr1); rw [Real.log_inv] at this; linarith
    have hexp : Real.log r * t = -Real.log N := by
      dsimp only [t]; rw [Real.log_inv]; field_simp [hlogr_ne]
    rw [hexp, Real.exp_neg, Real.exp_log hN_rpos]
  have hdisj_k := ballTree_pairwise_disjoint B hnest hdisj
  let π : (ℕ → Fin N) → X :=
    fun ω ↦ (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose
  have hπ_mem : ∀ (ω : ℕ → Fin N) (k : ℕ), π ω ∈ (B k (fun i : Fin k ↦ ω i.val)).toSet :=
    fun ω k ↦ Set.mem_iInter.mp
      (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose_spec.1 k
  have hπ_cont : Continuous π := ballTree_continuous_limit hr0 hr1 B hrad π hπ_mem
  have hπ_meas : Measurable π := hπ_cont.measurable
  let μ₀ : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)⟩
  let _ : ∀ _ : ℕ, IsProbabilityMeasure μ₀ := fun _ ↦ hμ₀_prob
  let P : Measure (ℕ → Fin N) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let ν : Measure X := P.map π
  let cyl : ∀ k : ℕ, (Fin k → Fin N) → Set (ℕ → Fin N) :=
    fun k w ↦ Set.pi (Finset.range k : Set ℕ) fun i ↦ if h : i < k then {w ⟨i, h⟩} else Set.univ
  have hP_cyl : ∀ k w, P (cyl k w) = ((N : ℝ≥0∞)⁻¹) ^ k := fun k w ↦ by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_congr rfl (g := fun _ ↦ (N : ℝ≥0∞)⁻¹) fun i hi ↦ by
        simp [Finset.mem_range.mp hi, μ₀, smul_apply],
      Finset.prod_const, Finset.card_range]
  let K_bound : ℝ := (c₂ / c₁) * 3 ^ s
  have hK_pos : 0 < K_bound :=
    mul_pos (div_pos hμ.c₂_pos hμ.c₁_pos) (Real.rpow_pos_of_pos (by norm_num) s)
  set C : ℝ≥0∞ := ENNReal.ofReal (K_bound * (N : ℝ) / r₀ ^ t)
  have hFrost : IsFrostmanMeasure ν t C (Real.toNNReal r₀) := by
    refine isFrostmanMeasure_of_closedBall_le (Real.toNNReal_pos.mpr hr₀) ENNReal.ofReal_ne_top
      fun z ρ hρ_le ↦ ?_
    have hρ_le_r₀ : (ρ : ℝ) ≤ r₀ := by
      have := NNReal.coe_le_coe.mpr hρ_le; rwa [Real.coe_toNNReal r₀ hr₀.le] at this
    rcases eq_zero_or_pos ρ with rfl | hρ_pos
    · have hle_k : ∀ k : ℕ, ν {z} ≤ ((N : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
        rw [Measure.map_apply hπ_meas (measurableSet_singleton z)]
        by_cases hne : ∃ w : Fin k → Fin N, z ∈ (B k w).toSet
        · obtain ⟨w, hw⟩ := hne
          refine (measure_mono (t := cyl k w) fun ω hω i hi ↦ ?_).trans_eq (hP_cyl k w)
          have hik : i < k := Finset.mem_range.mp hi
          simp only [hik, ↓reduceDIte, Set.mem_singleton_iff]
          have hω_eq : (fun j : Fin k ↦ ω j.val) = w := by
            by_contra hdiff
            exact Set.disjoint_left.mp (hdisj_k k hdiff) (hπ_mem ω k)
              ((Set.mem_singleton_iff.mp hω).symm ▸ hw)
          exact congrFun hω_eq ⟨i, hik⟩
        · push Not at hne
          rw [show π ⁻¹' {z} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
            hne (fun i : Fin k ↦ ω i.val) ((Set.mem_singleton_iff.mp hω) ▸ hπ_mem ω k),
            measure_empty]
          exact zero_le
      have htend_N : Tendsto (fun k : ℕ ↦ ((N : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [ENNReal.inv_lt_one]; exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hN)
      rw [NNReal.coe_zero, Metric.closedBall_zero,
        le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_N hle_k) zero_le]
      exact zero_le
    · have hρ_rpos : (0 : ℝ) < ρ := hρ_pos
      have hex_n : ∃ n : ℕ, r ^ n * r₀ < (ρ : ℝ) :=
        ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const r₀ :
          Tendsto (fun n : ℕ ↦ r ^ n * r₀) atTop (𝓝 0)).eventually (gt_mem_nhds hρ_rpos)).exists
      let n := Nat.find hex_n; have hn_lt : r ^ n * r₀ < (ρ : ℝ) := Nat.find_spec hex_n
      have hn_pos : 0 < n := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero, one_mul] at hn_lt; linarith
      let k := n - 1
      have hρ_gt : r ^ (k + 1) * r₀ < (ρ : ℝ) := (Nat.sub_add_cancel hn_pos) ▸ hn_lt
      have hρ_le_k : (ρ : ℝ) ≤ r ^ k * r₀ := not_lt.mp (Nat.find_min hex_n (by omega))
      set S : Finset (Fin k → Fin N) :=
        Finset.univ.filter fun w ↦ ((B k w).toSet ∩ Metric.closedBall z (ρ : ℝ)).Nonempty
      have hcard_le : (S.card : ℝ) ≤ K_bound :=
        ballTree_card_inter_closedBall_le hμ hr0 hr1.le hr₀ h3r₀ B hrad hdisj_k k z hρ_le_k S
          fun w hw ↦ (Finset.mem_filter.mp hw).2
      have hν_le : ν (Metric.closedBall z (ρ : ℝ)) ≤
          ENNReal.ofReal K_bound * ((N : ℝ≥0∞)⁻¹) ^ k := by
        rw [Measure.map_apply hπ_meas Metric.isClosed_closedBall.measurableSet]
        calc P (π ⁻¹' Metric.closedBall z (ρ : ℝ))
            ≤ P (⋃ w ∈ S, cyl k w) := measure_mono fun ω hω ↦
              Set.mem_iUnion₂.mpr ⟨fun i ↦ ω i.val,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π ω, hπ_mem ω k, hω⟩⟩,
                fun i hi ↦ by simp [Finset.mem_range.mp hi]⟩
          _ ≤ ∑ w ∈ S, P (cyl k w) := measure_biUnion_finset_le S _
          _ = (S.card : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ k := by simp [hP_cyl]
          _ ≤ ENNReal.ofReal K_bound * ((N : ℝ≥0∞)⁻¹) ^ k :=
              mul_le_mul_left
                (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard_le) _
      have hrpow_bound : ((N : ℝ)⁻¹) ^ k ≤ ((N : ℝ) / r₀ ^ t) * (ρ : ℝ) ^ t := by
        have h1 : (r ^ (k + 1) * r₀) ^ t ≤ (ρ : ℝ) ^ t :=
          Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr0.le _) hr₀.le) hρ_gt.le ht_pos.le
        rw [Real.mul_rpow (pow_nonneg hr0.le _) hr₀.le, ← Real.rpow_natCast r (k + 1),
          ← Real.rpow_mul hr0.le, mul_comm ((k + 1 : ℕ) : ℝ) t, Real.rpow_mul hr0.le, hrt_eq,
          Real.rpow_natCast, pow_succ] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hr₀ t)]
        have h2 := mul_le_mul_of_nonneg_left h1 hN_rpos.le
        have hcancel : (N : ℝ) * (((N : ℝ)⁻¹ ^ k * (N : ℝ)⁻¹) * r₀ ^ t) =
            (N : ℝ)⁻¹ ^ k * r₀ ^ t := by have hne := hN_rpos.ne'; field_simp [hne]
        linarith
      refine hν_le.trans ?_
      rw [show ((N : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal (((N : ℝ)⁻¹) ^ k) by
            rw [ENNReal.ofReal_pow (inv_nonneg.mpr hN_rpos.le),
              ENNReal.ofReal_inv_of_pos hN_rpos, ENNReal.ofReal_natCast],
        show (ρ : ℝ≥0∞) ^ t = ENNReal.ofReal ((ρ : ℝ) ^ t) by
            rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hρ_rpos],
        ← ENNReal.ofReal_mul hK_pos.le,
        ← ENNReal.ofReal_mul
          (div_nonneg (mul_nonneg hK_pos.le hN_rpos.le) (Real.rpow_nonneg hr₀.le t))]
      exact ENNReal.ofReal_le_ofReal (by
        calc K_bound * (N : ℝ)⁻¹ ^ k
            ≤ K_bound * ((N : ℝ) / r₀ ^ t * (ρ : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left hrpow_bound hK_pos.le
          _ = K_bound * (N : ℝ) / r₀ ^ t * (ρ : ℝ) ^ t := by ring)
  have hν_range : ν (Set.range π) ≠ 0 := by
    rw [Measure.map_apply hπ_meas
      (Set.image_univ ▸ (isCompact_univ.image hπ_cont).isClosed.measurableSet),
      Set.preimage_range, measure_univ]
    exact one_ne_zero
  exact (hFrost.ofReal_le_dimH hν_range).trans
    (dimH_mono (Set.range_subset_iff.mpr fun ω ↦
      hlim ω (ballTree_branch_existsUnique hr0 hr1 hr₀ B hrad hnest ω).choose_spec.1))

private lemma exists_separated_children_of_isAhlforsRegularUpTo {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    {A : ClosedBall X} (hA : IsPosBall A) (h2A : ENNReal.ofReal (2 * A.radius) < R₀)
    {m : ℕ} (hm : 8 ≤ m) :
    let ε : ℝ := 1 / (m : ℝ)
    let N : ℕ := Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s)
    ∃ p : Fin N → X,
      (∀ j, dist (p j) A.center ≤ A.radius / 2) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ε * A.radius < dist (p j₁) (p j₂)) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge8 : (8 : ℝ) ≤ m := by exact_mod_cast hm
  let ε : ℝ := 1 / (m : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by dsimp [ε]; rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
  let rA : ℝ := A.radius
  have hrA : 0 < rA := hA.radius_pos
  let isValid : Finset X → Prop := fun F ↦
    (∀ x ∈ F, dist x A.center ≤ rA / 2) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε * rA < dist x y
  have hbound : ∀ F : Finset X, isValid F →
      F.card ≤ Nat.floor ((c₂ / c₁) * (2 * (m : ℝ)) ^ s) + 1 := by
    intro F hF
    have hdisj : (F : Set X).PairwiseDisjoint (fun x ↦ Metric.closedBall x (ε * rA / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
      rw [Metric.mem_closedBall] at hzx hzy
      have hsep := hF.2 x hx y hy hxy
      have htri := dist_triangle x z y; rw [dist_comm x z] at htri; linarith
    have hsub : ∀ x ∈ F, Metric.closedBall x (ε * rA / 2) ⊆ Metric.closedBall A.center rA := by
      intro x hx y hy; rw [Metric.mem_closedBall] at hy ⊢
      have htri := dist_triangle y x A.center
      linarith [hF.1 x hx, show ε * rA / 2 ≤ rA / 2 by nlinarith]
    have hball_lt : ENNReal.ofReal (ε * rA / 2) < R₀ :=
      (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt h2A
    have hA_lt : ENNReal.ofReal rA < R₀ := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2A
    have hlow : ∀ x ∈ F, ENNReal.ofReal (c₁ * (ε * rA / 2) ^ s) ≤
        μ (Metric.closedBall x (ε * rA / 2)) := fun x _ ↦ by
      have h := hμ.le_measure_inter_closedBall (Set.mem_univ x) (by positivity) hball_lt
      rwa [Set.univ_inter] at h
    have hup : μ (Metric.closedBall A.center rA) ≤ ENNReal.ofReal (c₂ * rA ^ s) := by
      have h := hμ.measure_inter_closedBall_le (Set.mem_univ A.center) hrA hA_lt
      rwa [Set.univ_inter] at h
    have hineq : (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * (ε * rA / 2) ^ s) ≤
        ENNReal.ofReal (c₂ * rA ^ s) :=
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * (ε * rA / 2) ^ s)
          = ∑ _x ∈ F, ENNReal.ofReal (c₁ * (ε * rA / 2) ^ s) := by simp
        _ ≤ ∑ x ∈ F, μ (Metric.closedBall x (ε * rA / 2)) := Finset.sum_le_sum hlow
        _ = μ (⋃ x ∈ F, Metric.closedBall x (ε * rA / 2)) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)).symm
        _ ≤ μ (Metric.closedBall A.center rA) := measure_mono (Set.iUnion₂_subset hsub)
        _ ≤ ENNReal.ofReal (c₂ * rA ^ s) := hup
    have hup_nn : 0 ≤ c₂ * rA ^ s := mul_nonneg hμ.c₂_pos.le (Real.rpow_nonneg hrA.le s)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff hup_nn] at hineq
    have h_alg : ε * rA / 2 = rA / (2 * (m : ℝ)) := by dsimp [ε]; ring
    rw [h_alg, Real.div_rpow hrA.le (by positivity)] at hineq
    have hrAs_pos : 0 < rA ^ s := Real.rpow_pos_of_pos hrA s
    have h2ms_pos : 0 < (2 * (m : ℝ)) ^ s := Real.rpow_pos_of_pos (by positivity) s
    have hF_real : (F.card : ℝ) ≤ (c₂ / c₁) * (2 * (m : ℝ)) ^ s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ.c₁_pos]
      have h2 := mul_le_mul_of_nonneg_right hineq h2ms_pos.le
      have h3 : (F.card : ℝ) * (c₁ * (rA ^ s / (2 * (m : ℝ)) ^ s)) * (2 * (m : ℝ)) ^ s =
          ((F.card : ℝ) * c₁) * rA ^ s := by field_simp [h2ms_pos.ne']
      rw [h3] at h2
      have h4 := div_le_div_of_nonneg_right h2 hrAs_pos.le
      rw [mul_div_cancel_right₀ _ hrAs_pos.ne'] at h4
      rw [mul_right_comm c₂ (rA ^ s) ((2 * (m : ℝ)) ^ s),
        mul_div_cancel_right₀ _ hrAs_pos.ne'] at h4
      exact h4
    exact Nat.le_succ_of_le (Nat.le_floor hF_real)
  let Bnd := Nat.floor ((c₂ / c₁) * (2 * (m : ℝ)) ^ s) + 1
  let S_cards : Set ℕ := {k | ∃ F : Finset X, isValid F ∧ F.card = k}
  have hS_ne : S_cards.Nonempty := ⟨0, ∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, rfl⟩
  have hS_bdd : BddAbove S_cards := ⟨Bnd, fun k ⟨F, hF, hk⟩ ↦ hk ▸ hbound F hF⟩
  obtain ⟨P, hP_val, hP_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hP_cov : Metric.closedBall A.center (rA / 2) ⊆ ⋃ x ∈ P, Metric.closedBall x (ε * rA) := by
    intro y hy; by_contra hy_not
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hy_not
    have hyP : y ∉ P := fun hyP ↦ by have := hy_not y hyP; rw [dist_self] at this; nlinarith
    have hins_val : isValid (insert y P) := by
      refine ⟨fun z hz ↦ ?_, fun x hx z hz hxz ↦ ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact Metric.mem_closedBall.mp hy
        · exact hP_val.1 z hzP
      · rcases Finset.mem_insert.mp hx with rfl | hxP <;>
          rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact absurd rfl hxz
        · simpa [dist_comm] using hy_not z hzP
        · simpa [dist_comm] using hy_not x hxP
        · exact hP_val.2 x hxP z hzP hxz
    have hins_le : (insert y P).card ≤ sSup S_cards := le_csSup hS_bdd ⟨insert y P, hins_val, rfl⟩
    rw [Finset.card_insert_of_notMem hyP, hP_card] at hins_le; omega
  have hrA2_lt : ENNReal.ofReal (rA / 2) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2A
  have hεrA_lt : ENNReal.ofReal (ε * rA) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt h2A
  have hcov_ineq : ENNReal.ofReal (c₁ * (rA / 2) ^ s) ≤
      (P.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (ε * rA) ^ s) := by
    calc ENNReal.ofReal (c₁ * (rA / 2) ^ s)
        ≤ μ (Metric.closedBall A.center (rA / 2)) := by
          have h := hμ.le_measure_inter_closedBall (Set.mem_univ A.center) (by positivity) hrA2_lt
          rwa [Set.univ_inter] at h
      _ ≤ μ (⋃ x ∈ P, Metric.closedBall x (ε * rA)) := measure_mono hP_cov
      _ ≤ ∑ x ∈ P, μ (Metric.closedBall x (ε * rA)) := measure_biUnion_finset_le P _
      _ ≤ ∑ _x ∈ P, ENNReal.ofReal (c₂ * (ε * rA) ^ s) := Finset.sum_le_sum fun x _ ↦ by
          have h := hμ.measure_inter_closedBall_le (Set.mem_univ x) (by positivity) hεrA_lt
          rwa [Set.univ_inter] at h
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (ε * rA) ^ s) := by simp
  have hc₂ε_nn : 0 ≤ (P.card : ℝ) * (c₂ * (ε * rA) ^ s) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hμ.c₂_pos.le (Real.rpow_nonneg (mul_nonneg hε0.le hrA.le) s))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hc₂ε_nn] at hcov_ineq
  have hP_ge : (c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s ≤ (P.card : ℝ) := by
    have h2s_pos : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s
    have hrAs_pos : (0 : ℝ) < rA ^ s := Real.rpow_pos_of_pos hrA s
    have hms_pos : (0 : ℝ) < (m : ℝ) ^ s := Real.rpow_pos_of_pos hm_pos s
    rw [Real.div_rpow hrA.le two_pos.le,
      show ε * rA = rA / (m : ℝ) by dsimp [ε]; ring,
      Real.div_rpow hrA.le hm_pos.le] at hcov_ineq
    have h1 := mul_le_mul_of_nonneg_right hcov_ineq hms_pos.le
    have h2 : (P.card : ℝ) * (c₂ * (rA ^ s / (m : ℝ) ^ s)) * (m : ℝ) ^ s =
        (P.card : ℝ) * c₂ * rA ^ s := by field_simp [hms_pos.ne']
    rw [h2] at h1; rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hμ.c₂_pos h2s_pos)]
    have h3 : (c₁ * (rA ^ s / 2 ^ s)) * (m : ℝ) ^ s * 2 ^ s =
        (c₁ * (m : ℝ) ^ s) * rA ^ s := by field_simp [h2s_pos.ne']
    have h4 := mul_le_mul_of_nonneg_right h1 h2s_pos.le
    rw [h3] at h4
    have h5 := div_le_div_of_nonneg_right h4 hrAs_pos.le
    rw [mul_div_cancel_right₀ _ hrAs_pos.ne',
      show (P.card : ℝ) * c₂ * rA ^ s * 2 ^ s = ((P.card : ℝ) * (c₂ * 2 ^ s)) * rA ^ s by ring,
      mul_div_cancel_right₀ _ hrAs_pos.ne'] at h5
    exact h5
  let N : ℕ := Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s)
  obtain ⟨Q, hQP, hQ_card⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hP_ge)
  let e : Fin N ≃ Q := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ_card])).symm
  refine ⟨fun j ↦ (e j).val, fun j ↦ hP_val.1 (e j).val (hQP (e j).property), fun j₁ j₂ hne ↦ ?_⟩
  exact hP_val.2 (e j₁).val (hQP (e j₁).property) (e j₂).val (hQP (e j₂).property) fun h ↦
    hne (e.injective (Subtype.ext h))

private noncomputable def childBallOfNode {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    (B₀ : ClosedBall X) (hB₀_pos : IsPosBall B₀) (h3B₀ : ENNReal.ofReal (3 * B₀.radius) < R₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 8 ≤ m) (τ : AliceStrategy X)
    (hτ_leg : IsLegalAliceStrategy α (1 / (4 * (m : ℝ))) τ)
    (k : ℕ) (hPrev : Fin (k + 1) → ClosedBall X)
    (hpre_k : IsLegalBobPrefix α (1 / (4 * (m : ℝ))) k hPrev (prefixAlice τ hPrev))
    (hrad_k : (hPrev (Fin.last k)).radius = (α * (1 / (4 * (m : ℝ)))) ^ k * B₀.radius)
    (j : Fin (Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s))) : ClosedBall X :=
  let γ : ℝ := 1 / (4 * (m : ℝ))
  have hA_leg := hτ_leg k hPrev hpre_k
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    dsimp [γ]; rw [div_le_one (by positivity)]; linarith
  have hA_rad_le : (τ k hPrev).radius ≤ B₀.radius := by
    rw [hA_leg.2.2, hrad_k, ← mul_assoc]
    exact mul_le_of_le_one_left hB₀_pos.radius_nonneg
      ((mul_le_of_le_one_left (pow_nonneg (mul_nonneg hα0.le hγ0) k) hα1).trans
        (pow_le_one₀ (mul_nonneg hα0.le hγ0) ((mul_le_of_le_one_left hγ0 hα1).trans hγ1)))
  have h2A : ENNReal.ofReal (2 * (τ k hPrev).radius) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith [hB₀_pos.radius_nonneg])).trans_lt h3B₀
  let p := (exists_separated_children_of_isAhlforsRegularUpTo hμ hA_leg.1 h2A hm).choose
  ⟨p j, γ * (τ k hPrev).radius⟩

private lemma childBallOfNode_spec {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    (B₀ : ClosedBall X) (hB₀_pos : IsPosBall B₀) (h3B₀ : ENNReal.ofReal (3 * B₀.radius) < R₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 8 ≤ m) (τ : AliceStrategy X)
    (hτ_leg : IsLegalAliceStrategy α (1 / (4 * (m : ℝ))) τ)
    (k : ℕ) (hPrev : Fin (k + 1) → ClosedBall X)
    (hpre_k : IsLegalBobPrefix α (1 / (4 * (m : ℝ))) k hPrev (prefixAlice τ hPrev))
    (hrad_k : (hPrev (Fin.last k)).radius = (α * (1 / (4 * (m : ℝ)))) ^ k * B₀.radius) :
    let γ : ℝ := 1 / (4 * (m : ℝ))
    let child := childBallOfNode hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k hPrev hpre_k hrad_k
    (∀ j, IsLegalMove γ (τ k hPrev) (child j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (child j₁).toSet (child j₂).toSet) := by
  intro γ child
  have hA_leg := hτ_leg k hPrev hpre_k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hγ1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by positivity)]; linarith
  have hA_rad_le : (τ k hPrev).radius ≤ B₀.radius := by
    rw [hA_leg.2.2, hrad_k, ← mul_assoc]
    exact mul_le_of_le_one_left hB₀_pos.radius_nonneg
      ((mul_le_of_le_one_left (pow_nonneg (mul_nonneg hα0.le hγ_pos.le) k) hα1).trans
        (pow_le_one₀ (mul_nonneg hα0.le hγ_pos.le)
          ((mul_le_of_le_one_left hγ_pos.le hα1).trans hγ1)))
  have h2A : ENNReal.ofReal (2 * (τ k hPrev).radius) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith [hB₀_pos.radius_nonneg])).trans_lt h3B₀
  have hp := (exists_separated_children_of_isAhlforsRegularUpTo hμ hA_leg.1 h2A hm).choose_spec
  refine ⟨fun j ↦ ⟨mul_pos hγ_pos hA_leg.1.radius_pos, ?_, rfl⟩, fun j₁ j₂ hne ↦ ?_⟩
  · refine ClosedBall.toSet_subset_toSet_of_dist_add_le ?_
    have hγ_le_half : γ ≤ 1 / 2 := by
      dsimp [γ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := hp.1 j
    dsimp only [child, childBallOfNode]
    change dist _ (τ k hPrev).center + γ * (τ k hPrev).radius ≤ (τ k hPrev).radius
    nlinarith [hA_leg.1.radius_nonneg]
  · rw [Set.disjoint_left]; intro y hy1 hy2
    rw [ClosedBall.mem_toSet_iff] at hy1 hy2
    dsimp only [child, childBallOfNode] at hy1 hy2
    change dist y _ ≤ γ * (τ k hPrev).radius at hy1 hy2
    let p := (exists_separated_children_of_isAhlforsRegularUpTo hμ hA_leg.1 h2A hm).choose
    have hsep := hp.2 j₁ j₂ hne
    have htri := dist_triangle (p j₁) y (p j₂); rw [dist_comm (p j₁) y] at htri
    have h2γ : 2 * (γ * (τ k hPrev).radius) < (1 / (m : ℝ)) * (τ k hPrev).radius := by
      dsimp [γ]
      rw [show 2 * (1 / (4 * (m : ℝ)) * (τ k hPrev).radius) =
          (1 / (2 * (m : ℝ))) * (τ k hPrev).radius by ring]
      exact mul_lt_mul_of_pos_right
        (by rw [div_lt_div_iff₀ (by positivity) hm_pos]; linarith) hA_leg.1.radius_pos
    linarith

private noncomputable def metricGameBallTreeHist {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    (B₀ : ClosedBall X) (hB₀_pos : IsPosBall B₀) (h3B₀ : ENNReal.ofReal (3 * B₀.radius) < R₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 8 ≤ m) (τ : AliceStrategy X)
    (hτ_leg : IsLegalAliceStrategy α (1 / (4 * (m : ℝ))) τ) :
    ∀ k : ℕ, (Fin k → Fin (Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s))) →
      {B : Fin (k + 1) → ClosedBall X //
        IsLegalBobPrefix α (1 / (4 * (m : ℝ))) k B (prefixAlice τ B) ∧
        (B (Fin.last k)).radius = (α * (1 / (4 * (m : ℝ)))) ^ k * B₀.radius}
  | 0, _ => ⟨fun _ ↦ B₀, ⟨hB₀_pos, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, by simp⟩
  | k + 1, w =>
    let γ : ℝ := 1 / (4 * (m : ℝ))
    let ih := metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k
      (fun i ↦ w i.castSucc)
    let hPrev := ih.val
    let hpre_k := ih.property.1
    let hrad_k := ih.property.2
    let hA_leg := hτ_leg k hPrev hpre_k
    let Bnext := childBallOfNode hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k hPrev hpre_k hrad_k
      (w (Fin.last k))
    have hBnext_leg : IsLegalMove γ (τ k hPrev) Bnext :=
      (childBallOfNode_spec hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k hPrev hpre_k hrad_k).1
        (w (Fin.last k))
    let hCur : Fin (k + 2) → ClosedBall X := Fin.snoc (α := fun _ ↦ ClosedBall X) hPrev Bnext
    have hCur_cast : ∀ i : Fin (k + 1), hCur i.castSucc = hPrev i := fun i ↦ by simp [hCur]
    have hCur_zero : hCur 0 = hPrev 0 := by simpa only [Fin.castSucc_zero] using hCur_cast 0
    have hpref_cast : ∀ j : Fin k, prefixAlice τ hCur j.castSucc = prefixAlice τ hPrev j :=
      fun j ↦ by
        rw [prefixAlice_apply, prefixAlice_apply]; congr 1; funext r
        exact hCur_cast ⟨r.val, by have := j.isLt; have := r.isLt; omega⟩
    have hpref_last : prefixAlice τ hCur (Fin.last k) = τ k hPrev := by
      rw [prefixAlice_apply]; congr 1; funext r; exact hCur_cast r
    ⟨hCur, ⟨hCur_zero ▸ hpre_k.1, fun j ↦ by
        cases j using Fin.lastCases with
        | last => rw [hpref_last, hCur_cast (Fin.last k)]; exact hA_leg
        | cast r => rw [hpref_cast r, hCur_cast r.castSucc]; exact hpre_k.2.1 r,
      fun j ↦ by
        cases j using Fin.lastCases with
        | last =>
          rw [hpref_last, Fin.succ_last]; dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_leg
        | cast r =>
          rw [hpref_cast r, show hCur r.castSucc.succ = hPrev r.succ by
            rw [show r.castSucc.succ = r.succ.castSucc by ext; simp]; exact hCur_cast r.succ]
          exact hpre_k.2.2 r⟩,
      by dsimp only [hCur]; rw [Fin.snoc_last, hBnext_leg.2.2, hA_leg.2.2, hrad_k, pow_succ]; ring⟩

private lemma metricGameBallTreeHist_snoc_last {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    (B₀ : ClosedBall X) (hB₀_pos : IsPosBall B₀) (h3B₀ : ENNReal.ofReal (3 * B₀.radius) < R₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 8 ≤ m) (τ : AliceStrategy X)
    (hτ_leg : IsLegalAliceStrategy α (1 / (4 * (m : ℝ))) τ) (k : ℕ)
    (w : Fin k → Fin (Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s)))
    (j : Fin (Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s))) :
    let node := metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k w
    (metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg (k + 1)
      (Fin.snoc w j)).val (Fin.last (k + 1)) =
      childBallOfNode hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k node.val node.property.1
          node.property.2 j := by
  have hw : (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ Fin _) w j i.castSucc) = w :=
    funext fun i ↦ by simp
  dsimp only [metricGameBallTreeHist]
  rw [Fin.snoc_last, Fin.snoc_last]; simp only [hw]

private lemma metricGameBallTreeHist_prefix_agree {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    (B₀ : ClosedBall X) (hB₀_pos : IsPosBall B₀) (h3B₀ : ENNReal.ofReal (3 * B₀.radius) < R₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (hm : 8 ≤ m) (τ : AliceStrategy X)
    (hτ_leg : IsLegalAliceStrategy α (1 / (4 * (m : ℝ))) τ)
    (ω : ℕ → Fin (Nat.ceil ((c₁ / (c₂ * 2 ^ s)) * (m : ℝ) ^ s))) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      (metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k
          (fun r : Fin k ↦ ω r.val)).val i =
        (metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg i.val
          (fun r : Fin i.val ↦ ω r.val)).val (Fin.last i.val)
  | 0, i => by obtain rfl : i = 0 := Fin.eq_zero i; rfl
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have hcast : (fun r : Fin k ↦ (fun s : Fin (k + 1) ↦ ω s.val) r.castSucc) =
          fun r : Fin k ↦ ω r.val := rfl
      have hsnoc_cast :
          (metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg (k + 1)
            (fun r : Fin (k + 1) ↦ ω r.val)).val j.castSucc =
          (metricGameBallTreeHist hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg k
            (fun r : Fin k ↦ ω r.val)).val j := by
        dsimp only [metricGameBallTreeHist]
        rw [Fin.snoc_castSucc, hcast]
      rw [hsnoc_cast]
      exact metricGameBallTreeHist_prefix_agree hμ B₀ hB₀_pos h3B₀ hα0 hα1 hm τ hτ_leg ω k j

private lemma tendsto_dim_ratio_ahlfors {s C₀ c : ℝ} (hC₀ : 0 < C₀) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦
      Real.log (C₀ * (m : ℝ) ^ s) / Real.log (c * (m : ℝ))) atTop (𝓝 s) := by
  have hden : Tendsto (fun m : ℕ ↦ 1 + Real.log c / Real.log (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hnum : Tendsto (fun m : ℕ ↦ s + Real.log C₀ / Real.log (m : ℝ)) atTop (𝓝 (s + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun m : ℕ ↦ (s + Real.log C₀ / Real.log (m : ℝ)) /
      (1 + Real.log c / Real.log (m : ℝ))) atTop (𝓝 ((s + 0) / (1 + 0))) :=
    hnum.div hden (by norm_num)
  rw [add_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hm
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
  rw [Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hm_pos s).ne', Real.log_rpow hm_pos,
    Real.log_mul hc.ne' hm_pos.ne']
  field_simp [hlogm_ne]; ring

/-- **Local Hausdorff dimension of $\alpha$-winning sets (lower bound)**:
on a complete metric space carrying an Ahlfors $s$-regular measure $\mu$ on `Set.univ` up to scale
$R_0$ ($s > 0$), if $S$ is $\alpha$-winning ($0 < \alpha < 1$), then for every $x_0 \in X$ and
$r_0 > 0$, `ENNReal.ofReal s ≤ dimH (S ∩ Metric.closedBall x₀ r₀)`. -/
theorem IsAlphaWinning.ofReal_le_dimH_inter_closedBall_of_isAhlforsRegularUpTo
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s)
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {S : Set X} (hS : IsAlphaWinning α S)
    (x₀ : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ENNReal.ofReal s ≤ dimH (S ∩ Metric.closedBall x₀ r₀) := by
  obtain ⟨r₁, -, hr₁_pos_enn, hr₁_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hμ.R₀_pos
  have hr₁_pos : 0 < r₁ := ENNReal.ofReal_pos.mp hr₁_pos_enn
  let R_init : ℝ := min r₀ (r₁ / 4)
  have hR_init_pos : 0 < R_init := lt_min hr₀ (by positivity)
  have h3R_init : ENNReal.ofReal (3 * R_init) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith [min_le_right r₀ (r₁ / 4)])).trans_lt hr₁_lt
  let B₀ : ClosedBall X := ⟨x₀, R_init⟩
  have hB₀_pos : IsPosBall B₀ := hR_init_pos
  have hB₀_sub : B₀.toSet ⊆ Metric.closedBall x₀ r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  let C₀ : ℝ := c₁ / (c₂ * 2 ^ s)
  have hC₀_pos : 0 < C₀ := div_pos hμ.c₁_pos (mul_pos hμ.c₂_pos (Real.rpow_pos_of_pos two_pos s))
  have hm_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ Nat.ceil (C₀ * (m : ℝ) ^ s) ∧ 8 ≤ m := by
    have htend : Tendsto (fun m : ℕ ↦ C₀ * (m : ℝ) ^ s) atTop atTop :=
      Tendsto.const_mul_atTop hC₀_pos
        ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop)
    filter_upwards [(htend.eventually_ge_atTop 2), Filter.eventually_ge_atTop 8] with m hm1 hm2
    exact ⟨Nat.lt_ceil.mpr (by exact_mod_cast (by linarith : (1 : ℝ) < C₀ * (m : ℝ) ^ s)), hm2⟩
  have hbound : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (Real.log (C₀ * (m : ℝ) ^ s) / Real.log ((4 / α) * (m : ℝ))) ≤
        dimH (S ∩ Metric.closedBall x₀ r₀) := by
    filter_upwards [hm_ev] with m ⟨hN, hm8⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let γ : ℝ := 1 / (4 * (m : ℝ))
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      dsimp [γ]; rw [div_lt_one (by positivity)]; linarith
    obtain ⟨τ, hτ_leg, hτ_win⟩ := hS γ hγ0 hγ1
    let N : ℕ := Nat.ceil (C₀ * (m : ℝ) ^ s)
    let B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall X := fun k w ↦
      (metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg k w).val
        (Fin.last k)
    have hαγ1 : α * γ < 1 := (mul_lt_of_lt_one_left hγ0 hα1).trans hγ1
    have htree : ENNReal.ofReal (Real.log N / Real.log (α * γ)⁻¹) ≤
        dimH (S ∩ Metric.closedBall x₀ r₀) := by
      refine ofReal_le_dimH_of_ballTree hμ hN (mul_pos hα0 hγ0) hαγ1 hB₀_pos h3R_init B
        (fun k w ↦ (metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg
          k w).property.2)
        (fun k w j ↦ ?_) (fun k w j₁ j₂ hne ↦ ?_) (fun ω ↦ ?_)
      · dsimp only [B]; rw [metricGameBallTreeHist_snoc_last]
        let hnode := metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg k w
        have hspec := childBallOfNode_spec hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg k
          hnode.val hnode.property.1 hnode.property.2
        exact (hspec.1 j).2.1.trans (hτ_leg k hnode.val hnode.property.1).2.1
      · dsimp only [B]; rw [metricGameBallTreeHist_snoc_last, metricGameBallTreeHist_snoc_last]
        let hnode := metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg k w
        exact (childBallOfNode_spec hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg k
          hnode.val hnode.property.1 hnode.property.2).2 j₁ j₂ hne
      · let Bseq : ℕ → ClosedBall X := fun k ↦ B k (fun i : Fin k ↦ ω i.val)
        have hhist_seq : ∀ k, (metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8
            τ hτ_leg k (fun i : Fin k ↦ ω i.val)).val = fun i : Fin (k + 1) ↦ Bseq i.val := fun k ↦
          funext fun i ↦ metricGameBallTreeHist_prefix_agree hμ B₀ hB₀_pos h3R_init hα0 hα1.le
            hm8 τ hτ_leg ω k i
        have hplay : IsLegalPlay α γ Bseq (playAlice τ Bseq) :=
          ⟨(metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8 τ hτ_leg 0
              Fin.elim0).property.1.1,
            fun k ↦ by
              have hk := (metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8
                τ hτ_leg (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).property.1.2.1 (Fin.last k)
              rw [hhist_seq (k + 1)] at hk; exact hk,
            fun k ↦ by
              have hk := (metricGameBallTreeHist hμ B₀ hB₀_pos h3R_init hα0 hα1.le hm8
                τ hτ_leg (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).property.1.2.2 (Fin.last k)
              rw [hhist_seq (k + 1)] at hk; exact hk⟩
        intro x hx
        obtain ⟨y, hyB, hyS⟩ := hτ_win Bseq hplay
        have hxy : x = y := (hplay.limitPoint_unique hαγ1 hx).trans
          (hplay.limitPoint_unique hαγ1 hyB).symm
        exact ⟨hxy ▸ hyS, hB₀_sub (Set.mem_iInter.mp hx 0)⟩
    have hlog_inv : (α * γ)⁻¹ = (4 / α) * (m : ℝ) := by dsimp [γ]; field_simp [hα0.ne', hm_pos.ne']
    have hlog_den_pos : 0 < Real.log ((4 / α) * (m : ℝ)) := by
      rw [← hlog_inv]; exact Real.log_pos ((one_lt_inv₀ (mul_pos hα0 hγ0)).mpr hαγ1)
    have hN_ge : C₀ * (m : ℝ) ^ s ≤ (N : ℝ) := Nat.le_ceil _
    have hlog_num_le : Real.log (C₀ * (m : ℝ) ^ s) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN_ge
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) htree
    rw [hlog_inv]
    exact div_le_div_of_nonneg_right hlog_num_le hlog_den_pos.le
  exact le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_dim_ratio_ahlfors hC₀_pos
    (div_pos (by norm_num) hα0))) hbound

/-- **Local Hausdorff dimension of winning sets on closed balls**: on a
complete Ahlfors $s$-regular metric space ($s > 0$) with finite total mass $\mu(X) < \infty$, every
winning set $S$ satisfies $\dim_{\mathrm{H}}(S \cap \overline{B}(x_0, r_0)) = s$ for all
$x_0 \in X$ and $r_0 > 0$. -/
theorem IsWinning.dimH_inter_closedBall_eq_of_isAhlforsRegularUpTo
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s)
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ) (hfin : μ Set.univ ≠ ⊤)
    {S : Set X} (hS : IsWinning S) (x₀ : X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    dimH (S ∩ Metric.closedBall x₀ r₀) = ENNReal.ofReal s := by
  obtain ⟨α, hα0, hα1, hα⟩ := hS
  have hup : dimH (S ∩ Metric.closedBall x₀ r₀) ≤ ENNReal.ofReal s :=
    (dimH_mono (Set.subset_univ _)).trans_eq (hμ.dimH_eq ⟨x₀, Set.mem_univ x₀⟩ hfin)
  exact le_antisymm hup (hα.ofReal_le_dimH_inter_closedBall_of_isAhlforsRegularUpTo
    hs hμ hα0 hα1 x₀ hr₀)

/-- **Local Hausdorff dimension of winning sets on open sets**: on a complete
Ahlfors $s$-regular metric space ($s > 0$) with $\mu(X) < \infty$, every winning set $S$ satisfies
$\dim_{\mathrm{H}}(S \cap U) = s$ for every nonempty open set $U \subseteq X$. -/
theorem IsWinning.dimH_inter_isOpen_eq_of_isAhlforsRegularUpTo
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s)
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ) (hfin : μ Set.univ ≠ ⊤)
    {S U : Set X} (hS : IsWinning S) (hU : IsOpen U) (hUne : U.Nonempty) :
    dimH (S ∩ U) = ENNReal.ofReal s := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hup : dimH (S ∩ U) ≤ ENNReal.ofReal s :=
    (dimH_mono (Set.subset_univ _)).trans_eq (hμ.dimH_eq ⟨x₀, Set.mem_univ x₀⟩ hfin)
  have hlow : ENNReal.ofReal s ≤ dimH (S ∩ U) :=
    (hS.dimH_inter_closedBall_eq_of_isAhlforsRegularUpTo hs hμ hfin x₀ (half_pos hr)).symm.trans_le
      (dimH_mono (Set.inter_subset_inter_right S hsub))
  exact le_antisymm hup hlow

/-- **Full Hausdorff dimension of winning sets**: on a nonempty complete Ahlfors
$s$-regular metric space ($s > 0$) with $\mu(X) < \infty$, every winning set $S$ satisfies
$\dim_{\mathrm{H}}(S) = s$. -/
theorem IsWinning.dimH_eq_of_isAhlforsRegularUpTo
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} (hs : 0 < s)
    (hμ : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ Set.univ) (hfin : μ Set.univ ≠ ⊤)
    {S : Set X} (hS : IsWinning S) :
    dimH S = ENNReal.ofReal s := by
  simpa using
    hS.dimH_inter_isOpen_eq_of_isAhlforsRegularUpTo hs hμ hfin isOpen_univ Set.univ_nonempty

end BallTreeMassDistribution

end MetricSchmidtGame
