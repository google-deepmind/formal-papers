module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Data.Nat.Nth

/-!
# Isolated Accumulation Point Convergence and Non-Compactness Sharpness

Metric-space formalization of Moré–Sorensen's isolated accumulation point convergence lemma
(Moré–Sorensen 1983, Lemma 4.10) under compact-range, local-compactness, and proper-space
hypotheses, plus a complete metric space (`lp (fun _ : ℕ ↦ ℝ) ⊤`) sharpness counterexample.

## Main declarations

- **Predicate**: `Metric.IsIsolatedClusterPt`, `Metric.isIsolatedClusterPt_def`,
  `Metric.isIsolatedClusterPt_iff`, `Metric.IsIsolatedClusterPt.mapClusterPt`,
  `Metric.IsIsolatedClusterPt.exists_ball_unique`, `Metric.isIsolatedClusterPt_of_tendsto`.
- **Moré–Sorensen Lemma 4.10**: `Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_range`,
  `Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall`,
  `Metric.tendsto_of_isIsolatedClusterPt_of_properSpace`, and `_subseq` variants
  (`_isCompact_range_subseq`, `_isCompact_closedBall_subseq`, `_properSpace_subseq`).
- **Counterexample (`lp (fun _ : ℕ ↦ ℝ) ⊤`)**: `Metric.lpCounterexampleSeq`,
  `Metric.lpCounterexampleSeq_norm_le_one`, `Metric.lpCounterexampleSeq_zero_cycle`,
  `Metric.lpCounterexampleSeq_peak`, `Metric.mapClusterPt_lpCounterexampleSeq_iff`,
  `Metric.isIsolatedClusterPt_lpCounterexampleSeq`, `Metric.tendsto_dist_succ_lpCounterexampleSeq`,
  `Metric.not_tendsto_lpCounterexampleSeq`, `Metric.not_isCompact_closedBall_lp_top`.
- **Witnesses on `ℝ`**: `Metric.tendsto_harmonic_via_isIsolatedClusterPt`,
  `Metric.even_zero_odd_one_step_sharpness_witness`.

## References

* Ren-Cang Li, Li Wang, Mei Yang, *An NPDo Approach for Tensor Block-Diagonalization*,
  arXiv:2605.12932 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Metric

section IsolatedClusterPt

/-- `y_star` is an isolated cluster point of `y : ℕ → X` if it is a cluster point of `y` and the
unique cluster point of `y` inside some open ball `ball y_star ε` (`ε > 0`). -/
@[expose] def IsIsolatedClusterPt {X : Type*} [MetricSpace X] (y : ℕ → X) (y_star : X) : Prop :=
  MapClusterPt y_star Filter.atTop y ∧
    ∃ ε > 0, ∀ z ∈ ball y_star ε, MapClusterPt z Filter.atTop y → z = y_star

/-- Definitional equality unfolding `Metric.IsIsolatedClusterPt`. -/
lemma isIsolatedClusterPt_def {X : Type*} [MetricSpace X] (y : ℕ → X) (y_star : X) :
    IsIsolatedClusterPt y y_star = (MapClusterPt y_star Filter.atTop y ∧
      ∃ ε > 0, ∀ z ∈ ball y_star ε, MapClusterPt z Filter.atTop y → z = y_star) := rfl

/-- Equivalence characterizing `Metric.IsIsolatedClusterPt`. -/
@[simp, grind =]
lemma isIsolatedClusterPt_iff {X : Type*} [MetricSpace X] (y : ℕ → X) (y_star : X) :
    IsIsolatedClusterPt y y_star ↔ MapClusterPt y_star Filter.atTop y ∧
      ∃ ε > 0, ∀ z ∈ ball y_star ε, MapClusterPt z Filter.atTop y → z = y_star := Iff.rfl

/-- An isolated cluster point is a cluster point. -/
lemma IsIsolatedClusterPt.mapClusterPt {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (h : IsIsolatedClusterPt y y_star) : MapClusterPt y_star Filter.atTop y := h.1

/-- An isolated cluster point admits an open ball containing no other cluster points of `y`. -/
lemma IsIsolatedClusterPt.exists_ball_unique {X : Type*} [MetricSpace X] {y : ℕ → X}
    {y_star : X} (h : IsIsolatedClusterPt y y_star) :
    ∃ ε > 0, ∀ z ∈ ball y_star ε, MapClusterPt z Filter.atTop y → z = y_star := h.2

/-- A convergent sequence in a metric space has its limit as an isolated cluster point. -/
theorem isIsolatedClusterPt_of_tendsto {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hlim : Filter.Tendsto y Filter.atTop (𝓝 y_star)) : IsIsolatedClusterPt y y_star :=
  ⟨hlim.mapClusterPt, 1, one_pos, fun _ _ hz ↦ eq_of_nhds_neBot (hz.clusterPt.mono hlim)⟩

end IsolatedClusterPt

section MoreSorensenLemma

private lemma tendsto_of_isolated_compact_core {X : Type*} [MetricSpace X]
    {y : ℕ → X} {y_star : X} {K : Set X} {δ : ℝ}
    (hK_compact : IsCompact K) (hδ_pos : 0 < δ) (hcluster : MapClusterPt y_star atTop y)
    (hisol : ∀ z ∈ K ∩ closedBall y_star δ, MapClusterPt z atTop y → z = y_star)
    (hmem : ∀ᶠ i in atTop, y i ∈ K ∨ δ < dist (y i) y_star)
    (hstep : ∀ I : Set ℕ, I.Infinite → Tendsto y (atTop ⊓ principal I) (𝓝 y_star) →
      ∃ J ⊆ I, J.Infinite ∧
        Tendsto (fun i ↦ dist (y i) (y (i + 1))) (atTop ⊓ principal J) (𝓝 0)) :
    Tendsto y atTop (𝓝 y_star) := by
  classical
  by_contra hnt
  have hfreq_out : ∃ᶠ i in atTop, δ < dist (y i) y_star := by
    by_contra hnot
    have hle : ∀ᶠ i in atTop, dist (y i) y_star ≤ δ := by simpa [not_frequently] using hnot
    have hKb : ∀ᶠ i in atTop, y i ∈ K ∩ closedBall y_star δ := (hmem.and hle).mono fun _ ⟨hi, h⟩ ↦
      ⟨hi.resolve_right (not_lt.mpr h), mem_closedBall.mpr h⟩
    exact hnt ((hK_compact.of_isClosed_subset (hK_compact.isClosed.inter isClosed_closedBall)
      Set.inter_subset_left).tendsto_nhds_of_unique_mapClusterPt hKb hisol)
  have h_annulus : ∀ η : ℝ, 0 < η →
      ∀ᶠ i in atTop, dist (y i) y_star < η ∨ δ < dist (y i) y_star := by
    intro η hη
    let A : Set X := K ∩ {z | η ≤ dist z y_star ∧ dist z y_star ≤ δ}
    have hA_comp : IsCompact A := hK_compact.of_isClosed_subset (hK_compact.isClosed.inter
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)))
      Set.inter_subset_left
    have hnotA : ∀ᶠ i in atTop, y i ∉ A := by
      by_contra hnot
      obtain ⟨z, hzA, hzC⟩ := hA_comp.exists_mapClusterPt_of_frequently
        ((not_eventually.mp hnot).mono fun _ hl ↦ not_not.mp hl)
      have hge := hzA.2.1
      rw [hisol z ⟨hzA.1, mem_closedBall.mpr hzA.2.2⟩ hzC, dist_self] at hge; linarith
    filter_upwards [hmem, hnotA] with i himem hinotA
    by_cases hgt : δ < dist (y i) y_star
    · exact Or.inr hgt
    · exact Or.inl (by_contra fun hge ↦
        by push Not at hge; exact hinotA ⟨himem.resolve_right hgt, hge, not_lt.mp hgt⟩)
  have h_jump : ∀ M k : ℕ, ∃ i, M ≤ i ∧
      dist (y i) y_star < δ / ((k : ℝ) + 2) ∧ δ < dist (y (i + 1)) y_star := by
    intro M k; set η : ℝ := δ / ((k : ℝ) + 2); have hη_pos : 0 < η := by positivity
    have hη_lt : η < δ := div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h_annulus η hη_pos)
    obtain ⟨m, hm_ge, hm_ball⟩ :=
      frequently_atTop.mp (hcluster.frequently (ball_mem_nhds y_star hη_pos)) (max M N)
    obtain ⟨n, _, hn_out⟩ := frequently_atTop.mp hfreq_out (m + 1)
    have hex : ∃ j, m < j ∧ η ≤ dist (y j) y_star := ⟨n, by omega, hη_lt.le.trans hn_out.le⟩
    let j := Nat.find hex; have hj_spec := Nat.find_spec hex
    let i := j - 1; have hj_eq : i + 1 = j := Nat.sub_add_cancel (Nat.one_le_of_lt hj_spec.1)
    have hi_ge : m ≤ i := Nat.le_sub_one_of_lt hj_spec.1
    refine ⟨i, le_trans (le_max_left M N) (le_trans hm_ge hi_ge), ?_,
      (hN (i + 1) (by omega)).resolve_left (not_lt.mpr (hj_eq ▸ hj_spec.2))⟩
    rcases eq_or_lt_of_le hi_ge with h_eq | h_lt
    · simpa only [← h_eq] using mem_ball.mp hm_ball
    · have hmin := Nat.find_min hex (show i < j by omega)
      simp only [not_and, not_le] at hmin; exact hmin h_lt
  let φ : ℕ → ℕ := Nat.rec (h_jump 0 0).choose fun k prev ↦ (h_jump (prev + 1) (k + 1)).choose
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (h_jump (φ k + 1) (k + 1)).choose_spec.1
  have hφ_prop : ∀ k : ℕ,
      dist (y (φ k)) y_star < δ / ((k : ℝ) + 2) ∧ δ < dist (y (φ k + 1)) y_star := fun k ↦ by
    cases k with
    | zero => simpa [φ] using (h_jump 0 0).choose_spec.2
    | succ k => simpa [φ] using (h_jump (φ k + 1) (k + 1)).choose_spec.2
  let I : Set ℕ := Set.range φ
  have hI_lim : Tendsto y (atTop ⊓ principal I) (𝓝 y_star) := by
    rw [Metric.tendsto_nhds]; intro r' hr'; obtain ⟨K, hK⟩ := exists_nat_gt (δ / r')
    refine eventually_inf_principal.mpr (eventually_atTop.mpr ⟨φ K, ?_⟩)
    rintro _ hi ⟨k, rfl⟩; have hKk : K ≤ k := hφ_strict.le_iff_le.mp hi
    have h2 : δ / ((k : ℝ) + 2) ≤ δ / ((K : ℝ) + 2) := by gcongr
    have hKr : δ / ((K : ℝ) + 2) < r' := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hr').mp hK]
    exact (hφ_prop k).1.trans (h2.trans_lt hKr)
  obtain ⟨J, hJI, hJ_inf, hJ_step⟩ :=
    hstep I (Set.infinite_range_of_injective hφ_strict.injective) hI_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_inf_principal.mp ((hI_lim.mono_left (inf_le_inf_left atTop
      (principal_mono.mpr hJI))) (ball_mem_nhds y_star (half_pos hδ_pos)))).and
     (eventually_inf_principal.mp (hJ_step (Iio_mem_nhds (half_pos hδ_pos)))))
  obtain ⟨_, hiJ, hiN⟩ := hJ_inf.exists_gt N; obtain ⟨k, rfl⟩ := hJI hiJ
  have htri := dist_triangle (y (φ k + 1)) (y (φ k)) y_star
  rw [dist_comm (y (φ k + 1)) (y (φ k))] at htri
  linarith [(hφ_prop k).2, mem_ball.mp ((hN (φ k) hiN.le).1 hiJ),
    Set.mem_Iio.mp ((hN (φ k) hiN.le).2 hiJ)]

private lemma hstep_set_of_subseq {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ y (φ k)) atTop (𝓝 y_star) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun k ↦ dist (y (φ (ψ k))) (y (φ (ψ k) + 1))) atTop (𝓝 0)) :
    ∀ I : Set ℕ, I.Infinite → Tendsto y (atTop ⊓ principal I) (𝓝 y_star) →
      ∃ J ⊆ I, J.Infinite ∧
        Tendsto (fun i ↦ dist (y i) (y (i + 1))) (atTop ⊓ principal J) (𝓝 0) := by
  intro I hI_inf hI_lim; let φ : ℕ → ℕ := Nat.nth (· ∈ I)
  have hI_pred : (Set.ofPred (· ∈ I)).Infinite := by simpa using hI_inf
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hI_pred
  have hφ_range : Set.range φ = I := by simpa using Nat.range_nth_of_infinite hI_pred
  obtain ⟨ψ, hψ_strict, hψ_lim⟩ := hstep φ hφ_strict (hI_lim.comp (tendsto_inf.mpr
    ⟨hφ_strict.tendsto_atTop,
      tendsto_principal.mpr (Eventually.of_forall fun k ↦ Nat.nth_mem_of_infinite hI_pred k)⟩))
  have hθ_strict : StrictMono (φ ∘ ψ) := hφ_strict.comp hψ_strict
  refine ⟨Set.range (φ ∘ ψ), fun _ ⟨k, hk⟩ ↦ hk ▸ hφ_range ▸ ⟨ψ k, rfl⟩,
    Set.infinite_range_of_injective hθ_strict.injective, ?_⟩
  rw [tendsto_def]; intro U hU; obtain ⟨K, hK⟩ := eventually_atTop.mp (hψ_lim hU)
  refine eventually_inf_principal.mpr (eventually_atTop.mpr ⟨(φ ∘ ψ) K, ?_⟩)
  rintro _ hi ⟨k, rfl⟩; exact hK k (hθ_strict.le_iff_le.mp hi)

/-- **Repaired Moré–Sorensen Lemma 4.10 (compact range)**: if `y : ℕ → X` lies in a compact set
`K`, `y_star` is an isolated cluster point of `y`, and every subsequence converging to `y_star` has
an infinite sub-subsequence with `dist (y i) (y (i + 1)) → 0`, then `y` converges to `y_star`. -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_range
    {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hK : ∃ K : Set X, IsCompact K ∧ ∀ i, y i ∈ K) (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ I : Set ℕ, I.Infinite →
      Filter.Tendsto y (Filter.atTop ⊓ Filter.principal I) (𝓝 y_star) →
      ∃ J ⊆ I, J.Infinite ∧ Filter.Tendsto (fun i ↦ dist (y i) (y (i + 1)))
        (Filter.atTop ⊓ Filter.principal J) (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) := by
  obtain ⟨K, hK_comp, hK_mem⟩ := hK; obtain ⟨hcluster, ε, hε_pos, hε_uniq⟩ := hiso
  exact tendsto_of_isolated_compact_core hK_comp (half_pos hε_pos) hcluster
    (fun z hz ↦ hε_uniq z (mem_ball.mpr
      (lt_of_le_of_lt (mem_closedBall.mp hz.2) (half_lt_self hε_pos))))
    (Eventually.of_forall fun i ↦ Or.inl (hK_mem i)) hstep

/-- **Repaired Moré–Sorensen Lemma 4.10 (local compactness at `y_star`)**: if `closedBall y_star r`
is compact (`r > 0`), `y_star` is an isolated cluster point of `y`, and every subsequence converging
to `y_star` has an infinite sub-subsequence with `dist (y i) (y (i + 1)) → 0`, then `y` converges
to `y_star`. -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall
    {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hloc : ∃ r > 0, IsCompact (closedBall y_star r)) (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ I : Set ℕ, I.Infinite →
      Filter.Tendsto y (Filter.atTop ⊓ Filter.principal I) (𝓝 y_star) →
      ∃ J ⊆ I, J.Infinite ∧ Filter.Tendsto (fun i ↦ dist (y i) (y (i + 1)))
        (Filter.atTop ⊓ Filter.principal J) (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) := by
  obtain ⟨r, hr_pos, hr_comp⟩ := hloc; obtain ⟨hcluster, ε, hε_pos, hε_uniq⟩ := hiso
  let δ : ℝ := min r (ε / 2)
  refine tendsto_of_isolated_compact_core hr_comp (lt_min hr_pos (half_pos hε_pos)) hcluster
    (fun z hz ↦ hε_uniq z (mem_ball.mpr ((mem_closedBall.mp hz.2).trans_lt
      ((min_le_right r (ε / 2)).trans_lt (half_lt_self hε_pos))))) ?_ hstep
  exact Eventually.of_forall fun i ↦ (le_or_gt (dist (y i) y_star) δ).elim
    (fun h ↦ Or.inl (mem_closedBall.mpr (h.trans (min_le_left r (ε / 2))))) Or.inr

/-- **Repaired Moré–Sorensen Lemma 4.10 (proper metric space)**: in a `ProperSpace`, an isolated
cluster point `y_star` with vanishing steps on sub-subsequences forces convergence to `y_star`. -/
theorem tendsto_of_isIsolatedClusterPt_of_properSpace
    {X : Type*} [MetricSpace X] [ProperSpace X] {y : ℕ → X} {y_star : X}
    (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ I : Set ℕ, I.Infinite →
      Filter.Tendsto y (Filter.atTop ⊓ Filter.principal I) (𝓝 y_star) →
      ∃ J ⊆ I, J.Infinite ∧ Filter.Tendsto (fun i ↦ dist (y i) (y (i + 1)))
        (Filter.atTop ⊓ Filter.principal J) (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) :=
  tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall
    ⟨1, one_pos, isCompact_closedBall y_star 1⟩ hiso hstep

/-- `StrictMono` subsequence variant of `tendsto_of_isIsolatedClusterPt_of_isCompact_range`. -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_range_subseq
    {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hK : ∃ K : Set X, IsCompact K ∧ ∀ i, y i ∈ K) (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Filter.Tendsto (fun k ↦ y (φ k)) Filter.atTop (𝓝 y_star) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun k ↦ dist (y (φ (ψ k))) (y (φ (ψ k) + 1))) Filter.atTop (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) :=
  tendsto_of_isIsolatedClusterPt_of_isCompact_range hK hiso (hstep_set_of_subseq hstep)

/-- `StrictMono` subsequence variant (`isCompact_closedBall`). -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall_subseq
    {X : Type*} [MetricSpace X] {y : ℕ → X} {y_star : X}
    (hloc : ∃ r > 0, IsCompact (closedBall y_star r)) (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Filter.Tendsto (fun k ↦ y (φ k)) Filter.atTop (𝓝 y_star) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun k ↦ dist (y (φ (ψ k))) (y (φ (ψ k) + 1))) Filter.atTop (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) :=
  tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall hloc hiso (hstep_set_of_subseq hstep)

/-- `StrictMono` subsequence variant of `tendsto_of_isIsolatedClusterPt_of_properSpace`. -/
theorem tendsto_of_isIsolatedClusterPt_of_properSpace_subseq
    {X : Type*} [MetricSpace X] [ProperSpace X] {y : ℕ → X} {y_star : X}
    (hiso : IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Filter.Tendsto (fun k ↦ y (φ k)) Filter.atTop (𝓝 y_star) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun k ↦ dist (y (φ (ψ k))) (y (φ (ψ k) + 1))) Filter.atTop (𝓝 0)) :
    Filter.Tendsto y Filter.atTop (𝓝 y_star) :=
  tendsto_of_isIsolatedClusterPt_of_properSpace hiso (hstep_set_of_subseq hstep)

end MoreSorensenLemma

section SharpnessCounterexample

private def cyclePos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => let p := cyclePos i; if p.2 + 1 < 2 * (p.1 + 1) then (p.1, p.2 + 1) else (p.1 + 1, 0)

private lemma cyclePos_spec (i : ℕ) : (cyclePos i).2 < 2 * ((cyclePos i).1 + 1) ∧
      i = (cyclePos i).1 * ((cyclePos i).1 + 1) + (cyclePos i).2 := by
  induction i with
  | zero => simp [cyclePos]
  | succ i ih =>
    rcases ih with ⟨_, _⟩; dsimp only [cyclePos]; split_ifs with h
    · exact ⟨h, by dsimp only; omega⟩
    · have : (cyclePos i).2 + 1 = 2 * ((cyclePos i).1 + 1) := by omega
      exact ⟨by omega, by dsimp only; linarith⟩

private lemma cyclePos_eq_of_lt {k r : ℕ} (hr : r < 2 * (k + 1)) :
    cyclePos (k * (k + 1) + r) = (k, r) := by
  rcases cyclePos_spec (k * (k + 1) + r) with ⟨_, heq⟩
  set k' := (cyclePos (k * (k + 1) + r)).1
  have hk : k' = k := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul hlt (by omega : k' + 2 ≤ k + 1); nlinarith
    · have := Nat.mul_le_mul hgt (by omega : k + 2 ≤ k' + 1); nlinarith
  exact Prod.ext hk (by rw [hk] at heq; omega)

private lemma tendsto_cyclePos_fst_atTop : Tendsto (fun i ↦ (cyclePos i).1) atTop atTop := by
  rw [tendsto_atTop_atTop]; refine fun K ↦ ⟨K * (K + 1), fun i hi ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt; rcases cyclePos_spec i with ⟨_, _⟩
  have := Nat.mul_le_mul hlt (by omega : (cyclePos i).1 + 2 ≤ K + 1); nlinarith

private noncomputable def triAmp (k r : ℕ) : ℝ :=
  ((min r (2 * (k + 1) - r) : ℕ) : ℝ) / ((k : ℝ) + 1)

private lemma abs_triAmp_succ_sub {k r : ℕ} (hr1 : r + 1 < 2 * (k + 1)) :
    |triAmp k (r + 1) - triAmp k r| = 1 / ((k : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set a := min r (2 * (k + 1) - r); set b := min (r + 1) (2 * (k + 1) - (r + 1))
  have hdiff : |(b : ℝ) - (a : ℝ)| = 1 := by
    rcases (by dsimp only [a, b]; omega : b = a + 1 ∨ a = b + 1) with h | h <;>
      rw [h] <;> push_cast <;> norm_num
  dsimp only [triAmp]; rw [← sub_div, abs_div, abs_of_pos hpos]
  exact congrArg (· / ((k : ℝ) + 1)) hdiff

/-- Bounded sequence in `lp (fun _ : ℕ ↦ ℝ) ⊤` walking along `e_k` in `1 / (k + 1)` steps. -/
noncomputable def lpCounterexampleSeq (i : ℕ) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  let p := cyclePos i; lp.single ⊤ p.1 (triAmp p.1 p.2)

/-- Every term of `lpCounterexampleSeq` lies in the closed unit ball around `0`. -/
theorem lpCounterexampleSeq_norm_le_one (i : ℕ) : ‖lpCounterexampleSeq i‖ ≤ 1 := by
  dsimp only [lpCounterexampleSeq]
  have hnn : 0 ≤ triAmp (cyclePos i).1 (cyclePos i).2 :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs, abs_of_nonneg hnn, triAmp,
    div_le_one (by positivity)]
  have hle : min (cyclePos i).2 (2 * ((cyclePos i).1 + 1) - (cyclePos i).2) ≤
      (cyclePos i).1 + 1 := (le_or_gt _ _).elim
    (fun h ↦ (min_le_left _ _).trans h)
    (fun _ ↦ (min_le_right _ _).trans (by have := (cyclePos_spec i).1; omega))
  exact (Nat.cast_le (α := ℝ).mpr hle).trans_eq (by push_cast; rfl)

/-- At the start `k * (k + 1)` of cycle `k`, `lpCounterexampleSeq` returns to `0`. -/
theorem lpCounterexampleSeq_zero_cycle (k : ℕ) : lpCounterexampleSeq (k * (k + 1)) = 0 := by
  have hpos : cyclePos (k * (k + 1)) = (k, 0) := by
    simpa using cyclePos_eq_of_lt (k := k) (r := 0) (by omega)
  have hamp : triAmp k 0 = 0 := by rw [triAmp, min_eq_left (Nat.zero_le _)]; simp
  simp [lpCounterexampleSeq, hpos, hamp]

/-- At the peak `k * (k + 1) + (k + 1)` of cycle `k`, `lpCounterexampleSeq` equals `e_k`. -/
theorem lpCounterexampleSeq_peak (k : ℕ) :
    lpCounterexampleSeq (k * (k + 1) + (k + 1)) = lp.single ⊤ k (1 : ℝ) := by
  have hpos := cyclePos_eq_of_lt (k := k) (r := k + 1) (by omega)
  have hamp : triAmp k (k + 1) = 1 := by
    rw [triAmp, show min (k + 1) (2 * (k + 1) - (k + 1)) = k + 1 by omega]
    push_cast; exact div_self (by positivity)
  simp [lpCounterexampleSeq, hpos, hamp]

/-- `0` is the unique cluster point of `lpCounterexampleSeq` in `lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem mapClusterPt_lpCounterexampleSeq_iff (z : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    MapClusterPt z Filter.atTop lpCounterexampleSeq ↔ z = 0 := by
  constructor
  · intro hz; ext m; rw [FunLike.coe_zero, Pi.zero_apply]; by_contra hne
    obtain ⟨i, _, hi_ball⟩ :=
      frequently_atTop.mp (hz.frequently (ball_mem_nhds z (abs_pos.mpr hne))) ((m + 1) * (m + 2))
    have hfst : m + 1 ≤ (cyclePos i).1 := by
      rcases cyclePos_spec i with ⟨_, _⟩; by_contra hlt; push Not at hlt
      have := Nat.mul_le_mul hlt (by omega : (cyclePos i).1 + 2 ≤ m + 2); nlinarith
    have happly0 : lpCounterexampleSeq i m = 0 :=
      lp.single_apply_ne ⊤ (cyclePos i).1 _ (Nat.ne_of_lt (Nat.lt_of_succ_le hfst))
    have hle : |z m| ≤ dist (lpCounterexampleSeq i) z := calc
      |z m| = ‖(z - lpCounterexampleSeq i) m‖ := by simp [happly0, Real.norm_eq_abs]
      _ ≤ ‖z - lpCounterexampleSeq i‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ m
      _ = dist (lpCounterexampleSeq i) z := by rw [dist_comm, dist_eq_norm]
    exact absurd (hle.trans_lt (mem_ball.mp hi_ball)) (lt_irrefl |z m|)
  · rintro rfl
    have hsub : Tendsto (fun k : ℕ ↦ lpCounterexampleSeq (k * (k + 1)))
        atTop (𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
      simp_rw [lpCounterexampleSeq_zero_cycle]; exact tendsto_const_nhds
    exact hsub.mapClusterPt.of_comp (tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_right k (Nat.succ_pos k))⟩)

/-- `0` is an isolated (and unique) cluster point of `lpCounterexampleSeq`. -/
theorem isIsolatedClusterPt_lpCounterexampleSeq : IsIsolatedClusterPt lpCounterexampleSeq 0 :=
  ⟨(mapClusterPt_lpCounterexampleSeq_iff 0).mpr rfl,
    1, one_pos, fun z _ hz ↦ (mapClusterPt_lpCounterexampleSeq_iff z).mp hz⟩

/-- Successive step lengths `dist (lpCounterexampleSeq i) (lpCounterexampleSeq (i + 1))` converge
to `0` along the entire sequence. -/
theorem tendsto_dist_succ_lpCounterexampleSeq :
    Filter.Tendsto
      (fun i ↦ dist (lpCounterexampleSeq i) (lpCounterexampleSeq (i + 1))) Filter.atTop (𝓝 0) := by
  have heq : ∀ i : ℕ, dist (lpCounterexampleSeq i) (lpCounterexampleSeq (i + 1)) =
      1 / (((cyclePos i).1 : ℝ) + 1) := fun i ↦ by
    dsimp only [lpCounterexampleSeq, cyclePos]; split_ifs with h
    · rw [dist_eq_norm, ← lp.single_sub, lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs,
        abs_sub_comm]; exact abs_triAmp_succ_sub h
    · have h0 : triAmp ((cyclePos i).1 + 1) 0 = 0 := by
        rw [triAmp, min_eq_left (Nat.zero_le _)]; simp
      have hlast : triAmp (cyclePos i).1 (cyclePos i).2 = 1 / (((cyclePos i).1 : ℝ) + 1) := by
        rw [triAmp, show min (cyclePos i).2 (2 * ((cyclePos i).1 + 1) - (cyclePos i).2) = 1 by
          have := (cyclePos_spec i).1; omega]; norm_num
      rw [h0, lp.single_zero, dist_zero_right, lp.norm_single ENNReal.zero_lt_top,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)), hlast]
  simp_rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_cyclePos_fst_atTop

/-- `lpCounterexampleSeq` fails to converge to `0`, proving compactness/local compactness is
essential in Moré–Sorensen Lemma 4.10 even in a complete metric space. -/
theorem not_tendsto_lpCounterexampleSeq :
    ¬ Filter.Tendsto lpCounterexampleSeq Filter.atTop (𝓝 0) := by
  intro hlim; obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (ball_mem_nhds 0 one_pos))
  have h1 : dist (lpCounterexampleSeq (N * (N + 1) + (N + 1))) 0 < 1 := hN _ (by omega)
  rw [lpCounterexampleSeq_peak, dist_zero_right, lp.norm_single ENNReal.zero_lt_top, norm_one] at h1
  exact lt_irrefl (1 : ℝ) h1

/-- Consequence of Moré–Sorensen Lemma 4.10 and `lpCounterexampleSeq`: no closed ball around `0`
of positive radius in `lp (fun _ : ℕ ↦ ℝ) ⊤` is compact. -/
theorem not_isCompact_closedBall_lp_top (r : ℝ) (hr : 0 < r) :
    ¬ IsCompact (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r) := fun hcomp ↦
  not_tendsto_lpCounterexampleSeq (tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall
    ⟨r, hr, hcomp⟩ isIsolatedClusterPt_lpCounterexampleSeq fun I hI _ ↦
      ⟨I, Set.Subset.rfl, hI, tendsto_dist_succ_lpCounterexampleSeq.mono_left inf_le_left⟩)

end SharpnessCounterexample

section RealWitnesses

/-- Positive witness on `ℝ`: `fun n ↦ 1 / ((n : ℝ) + 1)` via `ProperSpace`. -/
theorem tendsto_harmonic_via_isIsolatedClusterPt :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_isIsolatedClusterPt_of_properSpace (isIsolatedClusterPt_of_tendsto h0)
    fun I hI _ ↦ ⟨I, Set.Subset.rfl, hI, ?_⟩
  simpa [dist_self] using (h0.mono_left inf_le_left).dist
    ((h0.comp (tendsto_add_atTop_nat 1)).mono_left inf_le_left)

/-- Sharpness witness on `ℝ`: `fun n ↦ if Even n then (0 : ℝ) else 1` has `0` as an isolated
cluster point in a proper metric space, yet fails to converge to `0`. -/
theorem even_zero_odd_one_step_sharpness_witness :
    let y : ℕ → ℝ := fun n ↦ if Even n then 0 else 1
    IsIsolatedClusterPt y 0 ∧ ¬ Filter.Tendsto y Filter.atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun n ↦ if Even n then 0 else 1
  refine ⟨⟨?_, 1 / 2, by norm_num, fun z hz hzc ↦ ?_⟩, fun hlim ↦ ?_⟩
  · exact (show Tendsto (fun k : ℕ ↦ y (2 * k)) atTop (𝓝 0) by simp [y]).mapClusterPt.of_comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (by dsimp; omega : id k ≤ 2 * k)) tendsto_id)
  · have hcl : IsClosed ({(0 : ℝ), 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
    rcases hcl.mem_of_mapClusterPt hzc
        (Eventually.of_forall fun n ↦ by by_cases h : Even n <;> simp [h]) with rfl | rfl
    · rfl
    · have hlt := mem_ball.mp hz; rw [Real.dist_eq, sub_zero, abs_one] at hlt; norm_num at hlt
  · have hsub : Tendsto (fun k : ℕ ↦ y (2 * k + 1)) atTop (𝓝 0) := hlim.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (by dsimp; omega : id k ≤ 2 * k + 1)) tendsto_id)
    rw [show (fun k : ℕ ↦ y (2 * k + 1)) = fun _ ↦ 1 from funext fun k ↦ by simp [y]] at hsub
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)

end RealWitnesses

end Metric
