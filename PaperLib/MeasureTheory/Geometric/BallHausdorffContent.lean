module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.MeasureTheory.Geometric.LipschitzPerturbation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Open-Ball Hausdorff Content and Comparison API

Under standard Lean axioms, this module develops the $d$-dimensional open-ball Hausdorff content
$\mathcal{H}^d_{\infty,\mathrm{ball}}$ on pseudometric and metric spaces, its equivalence with
diameter-based Hausdorff content `MeasureTheory.hausdorffContent` and $d$-dimensional Hausdorff
measure `μH[d]` nullity, Lipschitz image scaling, and Euclidean volumetric bounds:

1. **Open-ball Hausdorff content (`MeasureTheory.ballHausdorffContent`)**: infimum of
   $\sum_{i=0}^\infty r_i^d$ over countable open-ball covers, monotonicity, finite and countable
   cover bounds, finite subadditivity, and $0$-dimensional nonemptiness characterization.
2. **Comparison with diameter Hausdorff content and Hausdorff measure**:
   `hausdorffContent_le_two_pow_mul_ballHausdorffContent`,
   `ballHausdorffContent_le_hausdorffContent`,
   `ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero`, and
   `ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero`.
3. **Lipschitz scaling and Euclidean ball bounds**:
   `lipschitzWith_ballHausdorffContent_image_le`,
   `lipschitzOnWith_ballHausdorffContent_image_le_real`,
   `rpow_le_ballHausdorffContent_ball`,
   `ballHausdorffContent_le_mul_euclideanHausdorffMeasure`, and singleton benchmark identities
   `ballHausdorffContent_singleton_zero` and `ballHausdorffContent_singleton_of_pos`.

## Main declarations

* `MeasureTheory.ballHausdorffContent`, `MeasureTheory.ballHausdorffContent_def`,
  `MeasureTheory.ballHausdorffContent_empty`, `MeasureTheory.ballHausdorffContent_mono`,
  `MeasureTheory.ballHausdorffContent_le_tsum`,
  `MeasureTheory.ballHausdorffContent_le_sum_finset`,
  `MeasureTheory.ballHausdorffContent_union_le`,
  `MeasureTheory.ballHausdorffContent_nonempty_zero`,
  `MeasureTheory.ballHausdorffContent_zero_eq_zero_iff`.
* `MeasureTheory.hausdorffContent_le_two_pow_mul_ballHausdorffContent`,
  `MeasureTheory.ballHausdorffContent_le_hausdorffContent`,
  `MeasureTheory.ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero`,
  `MeasureTheory.ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero`.
* `MeasureTheory.lipschitzWith_ballHausdorffContent_image_le`,
  `MeasureTheory.lipschitzOnWith_ballHausdorffContent_image_le_real`,
  `MeasureTheory.rpow_le_ballHausdorffContent_ball`,
  `MeasureTheory.ballHausdorffContent_le_mul_euclideanHausdorffMeasure`,
  `MeasureTheory.ballHausdorffContent_singleton_zero`,
  `MeasureTheory.ballHausdorffContent_singleton_of_pos`.
-/

public section

open Filter MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PseudoMetric

/-- The open-ball $d$-dimensional Hausdorff content $\mathcal{H}^d_{\infty,\mathrm{ball}}(S)$,
defined as the infimum of $\sum_{i=0}^\infty r_i^d$ over countable families of open balls
$B(x_i, r_i)$ covering $S$. -/
noncomputable def ballHausdorffContent {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) (S : Set Y) :
    ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (Y × ℝ≥0))
    (_ : S ⊆ ⋃ i, Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2),
    ∑' i, Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d

/-- Definitional unfolding of `MeasureTheory.ballHausdorffContent`. -/
theorem ballHausdorffContent_def {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) (S : Set Y) :
    ballHausdorffContent d S =
      ⨅ (c : ℕ → Option (Y × ℝ≥0))
        (_ : S ⊆ ⋃ i, Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2),
        ∑' i, Option.elim (c i) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d := by
  unfold ballHausdorffContent
  rfl

/-- The empty set has zero open-ball $d$-dimensional Hausdorff content. -/
@[simp]
theorem ballHausdorffContent_empty {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) :
    ballHausdorffContent d (∅ : Set Y) = 0 :=
  nonpos_iff_eq_zero.mp <| iInf₂_le_of_le (fun _ ↦ none) (by simp) (by simp)

/-- Monotonicity of `ballHausdorffContent` with respect to set inclusion. -/
theorem ballHausdorffContent_mono {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) {S T : Set Y}
    (hST : S ⊆ T) : ballHausdorffContent d S ≤ ballHausdorffContent d T :=
  le_iInf₂ fun c hc ↦ iInf₂_le c (hST.trans hc)

/-- Upper bound on `ballHausdorffContent` from any countable family of open balls covering $S$. -/
theorem ballHausdorffContent_le_tsum {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) {S : Set Y}
    (x : ℕ → Y) (r : ℕ → ℝ≥0) (hcov : S ⊆ ⋃ i, Metric.ball (x i) (r i)) :
    ballHausdorffContent d S ≤ ∑' i, (r i : ℝ≥0∞) ^ d := by
  refine iInf₂_le_of_le (fun i ↦ some (x i, r i)) ?_ le_rfl
  simpa using hcov

/-- Upper bound on `ballHausdorffContent` from any finite family of open balls covering $S$. -/
theorem ballHausdorffContent_le_sum_finset {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) {S : Set Y}
    {N : ℕ} (x : Fin N → Y) (r : Fin N → ℝ≥0)
    (hcov : S ⊆ ⋃ i : Fin N, Metric.ball (x i) (r i)) :
    ballHausdorffContent d S ≤ ∑ i : Fin N, (r i : ℝ≥0∞) ^ d := by
  let c : ℕ → Option (Y × ℝ≥0) :=
    fun n ↦ if hn : n < N then some (x ⟨n, hn⟩, r ⟨n, hn⟩) else none
  have hcov' : S ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ Metric.ball p.1 p.2 := by
    refine hcov.trans (iUnion_subset fun i ↦ subset_iUnion_of_subset i.val ?_)
    simp [c, i.isLt]
  refine (iInf₂_le c hcov').trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
    have hnot : ¬ n < N := by simpa [Finset.mem_range] using hn
    simp [c, hnot]]
  refine Finset.sum_bij (fun n hn ↦ ⟨n, Finset.mem_range.mp hn⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
    (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩)
    (fun n hn ↦ by simp [c, Finset.mem_range.mp hn])

/-- Finite subadditivity of `ballHausdorffContent`. -/
theorem ballHausdorffContent_union_le {Y : Type*} [PseudoMetricSpace Y] (d : ℝ) (S T : Set Y) :
    ballHausdorffContent d (S ∪ T) ≤ ballHausdorffContent d S + ballHausdorffContent d T := by
  have hcov (c₁ c₂ : ℕ → Option (Y × ℝ≥0))
      (hc₁ : S ⊆ ⋃ n, Option.elim (c₁ n) ∅ fun p ↦ Metric.ball p.1 p.2)
      (hc₂ : T ⊆ ⋃ n, Option.elim (c₂ n) ∅ fun p ↦ Metric.ball p.1 p.2) :
      ballHausdorffContent d (S ∪ T) ≤
        (∑' n, Option.elim (c₁ n) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d) +
        (∑' n, Option.elim (c₂ n) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d) := by
    let c : ℕ → Option (Y × ℝ≥0) := fun n ↦ if Even n then c₁ (n / 2) else c₂ (n / 2)
    have hST : S ∪ T ⊆ ⋃ n, Option.elim (c n) ∅ fun p ↦ Metric.ball p.1 p.2 := union_subset
      (hc₁.trans <| iUnion_subset fun k ↦ subset_iUnion_of_subset (2 * k) <| by simp [c])
      (hc₂.trans <| iUnion_subset fun k ↦ subset_iUnion_of_subset (2 * k + 1) <| by
        have hodd : ¬ Even (2 * k + 1) := by simp
        simp [c, hodd, show (2 * k + 1) / 2 = k by omega])
    refine (iInf₂_le c hST).trans_eq ?_
    let g : ℕ → ℝ≥0∞ := fun n ↦ Option.elim (c n) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d
    rw [← tsum_even_add_odd (f := g) CompleteLattice.summable CompleteLattice.summable]
    congr 1
    · exact tsum_congr fun k ↦ by simp [g, c]
    · exact tsum_congr fun k ↦ by
        have hodd : ¬ Even (2 * k + 1) := by simp
        simp [g, c, hodd, show (2 * k + 1) / 2 = k by omega]
  nth_rw 2 [ballHausdorffContent_def]
  rw [ENNReal.iInf_add]
  refine le_iInf fun c₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hc₁ ↦ ?_
  nth_rw 2 [ballHausdorffContent_def]
  rw [ENNReal.add_iInf]
  refine le_iInf fun c₂ ↦ ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hc₂ ↦ hcov c₁ c₂ hc₁ hc₂

/-- Every nonempty set has $0$-dimensional open-ball Hausdorff content at least $1$. -/
theorem ballHausdorffContent_nonempty_zero {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    (hS : S.Nonempty) : (1 : ℝ≥0∞) ≤ ballHausdorffContent 0 S := by
  obtain ⟨y, hy⟩ := hS
  refine le_iInf₂ fun c hc ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hy)
  cases hci : c i with
  | none => simp [hci] at hi
  | some p =>
    refine le_trans ?_
      (le_tsum (fun n ↦ Option.elim (c n) 0 fun q ↦ (q.2 : ℝ≥0∞) ^ (0 : ℝ)) i)
    simp [hci]

/-- A set has $0$-dimensional open-ball Hausdorff content zero if and only if it is empty. -/
@[simp]
theorem ballHausdorffContent_zero_eq_zero_iff {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) :
    ballHausdorffContent 0 S = 0 ↔ S = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have h1 := ballHausdorffContent_nonempty_zero (Set.ne_empty_iff_nonempty.mp hne)
  rw [h0] at h1
  exact absurd h1 (by simp)

/-- Every singleton has $0$-dimensional open-ball Hausdorff content equal to $1$. -/
@[simp]
theorem ballHausdorffContent_singleton_zero {Y : Type*} [PseudoMetricSpace Y] (y : Y) :
    ballHausdorffContent 0 ({y} : Set Y) = 1 := by
  refine le_antisymm ?_ (ballHausdorffContent_nonempty_zero (singleton_nonempty y))
  refine (ballHausdorffContent_le_sum_finset 0 (fun _ : Fin 1 ↦ y) (fun _ ↦ 1) ?_).trans (by simp)
  intro z hz
  rw [mem_singleton_iff.mp hz]
  exact mem_iUnion.mpr ⟨0, Metric.mem_ball_self zero_lt_one⟩

end PseudoMetric

section MetricComparison

/-- Diameter-based Hausdorff content is bounded by $2^d$ times open-ball Hausdorff content for
every $d \ge 0$. -/
theorem hausdorffContent_le_two_pow_mul_ballHausdorffContent {Y : Type*} [MetricSpace Y]
    {d : ℝ} (hd : 0 ≤ d) (S : Set Y) :
    hausdorffContent d S ≤ 2 ^ d * ballHausdorffContent d S := by
  have h20 : (2 : ℝ≥0∞) ^ d ≠ 0 :=
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2top : (2 : ℝ≥0∞) ^ d ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofNat_ne_top
  rw [ballHausdorffContent_def]
  simp_rw [ENNReal.mul_iInf_of_ne h20 h2top]
  refine le_iInf₂ fun c hc ↦ ?_
  let t : ℕ → Set Y := fun i ↦ Option.elim (c i) ∅ fun p ↦ Metric.ball p.1 p.2
  refine (iInf₂_le t hc).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  cases hci : c i with
  | none => simp [t, hci]
  | some p =>
    simp only [t, hci, Option.elim_some]
    by_cases hp : (0 : ℝ) < p.2
    · rw [iSup_pos (Metric.nonempty_ball.mpr hp)]
      have hdiam : ediam (Metric.ball p.1 (p.2 : ℝ)) ≤ 2 * (p.2 : ℝ≥0∞) := by
        refine ediam_le fun a ha b hb ↦ ?_
        have ha' : edist a p.1 < (p.2 : ℝ≥0∞) := by
          rw [eDist_nnDist, ENNReal.coe_lt_coe]
          exact Metric.mem_ball.mp ha
        have hb' : edist p.1 b < (p.2 : ℝ≥0∞) := by
          rw [edist_comm, eDist_nnDist, ENNReal.coe_lt_coe]
          exact Metric.mem_ball.mp hb
        exact (edist_triangle a p.1 b).trans
          ((add_le_add ha'.le hb'.le).trans_eq (two_mul _).symm)
      exact (ENNReal.rpow_le_rpow hdiam hd).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hd)
    · have hp0 : p.2 = 0 := le_antisymm (not_lt.mp hp) bot_le
      simp [hp0]

/-- Open-ball Hausdorff content is bounded above by diameter-based Hausdorff content whenever
$d > 0$, or when $d = 0$ and $S$ is bounded. -/
theorem ballHausdorffContent_le_hausdorffContent {Y : Type*} [MetricSpace Y]
    (S : Set Y) {d : ℝ} (hd : 0 < d ∨ (d = 0 ∧ Bornology.IsBounded S)) :
    ballHausdorffContent d S ≤ hausdorffContent d S := by
  rcases hd with hd_pos | ⟨rfl, hS_bdd⟩
  · refine le_iInf₂ fun t ht ↦ ?_
    by_cases htop : (∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) = ⊤
    · exact htop ▸ le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
    have hterm_fin : ∀ n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) ≠ ⊤ := fun n hnt ↦
      htop (top_unique (hnt ▸ le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ d) n))
    have hdiam_fin : ∀ n, (t n).Nonempty → ediam (t n) ≠ ⊤ := fun n hne hdt ↦
      hterm_fin n (by rw [iSup_pos hne, hdt, ENNReal.top_rpow_of_pos hd_pos])
    classical
    have hex_ball : ∀ n, ∃ opt : Option (Y × ℝ≥0),
        t n ⊆ Option.elim opt ∅ (fun p ↦ Metric.ball p.1 p.2) ∧
        (Option.elim opt 0 fun p ↦ (p.2 : ℝ≥0∞) ^ d) ≤
          (⨆ _ : (t n).Nonempty, ediam (t n) ^ d) + (δ n : ℝ≥0∞) := by
      intro n
      by_cases hne : (t n).Nonempty
      · have hne' : (t n).Nonempty := hne
        obtain ⟨x₀, hx₀⟩ := hne
        have hd_ne : ediam (t n) ≠ ⊤ := hdiam_fin n hne'
        obtain ⟨η, hη_pos, hη⟩ :=
          (Metric.continuousAt_iff.mp ((Real.continuous_rpow_const hd_pos.le).continuousAt
            (x := (ediam (t n)).toReal))) (δ n) (NNReal.coe_pos.mpr (hδ_pos n))
        let r : ℝ≥0 :=
          ⟨(ediam (t n)).toReal + η / 2, add_nonneg ENNReal.toReal_nonneg (half_pos hη_pos).le⟩
        refine ⟨some (x₀, r), fun y hy ↦ ?_, ?_⟩
        · rw [Option.elim_some, Metric.mem_ball, dist_comm, dist_edist]
          have hdist : (edist x₀ y).toReal ≤ (ediam (t n)).toReal :=
            ENNReal.toReal_mono hd_ne (edist_le_ediam_of_mem hx₀ hy)
          exact hdist.trans_lt (lt_add_of_pos_right _ (half_pos hη_pos))
        · rw [Option.elim_some, iSup_pos hne']
          have hr_lt : (r : ℝ) ^ d ≤ (ediam (t n)).toReal ^ d + (δ n : ℝ) := by
            have hdist_r : dist (r : ℝ) (ediam (t n)).toReal < η := by
              rw [Real.dist_eq, show (r : ℝ) - (ediam (t n)).toReal = η / 2 from
                add_sub_cancel_left _ _, abs_of_pos (half_pos hη_pos)]
              exact half_lt_self hη_pos
            have hlt := (abs_lt.mp (hη hdist_r)).2
            linarith
          let diamNN : ℝ≥0 := ⟨(ediam (t n)).toReal, ENNReal.toReal_nonneg⟩
          have hdiam_coe : (diamNN : ℝ≥0∞) = ediam (t n) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_toReal hd_ne
          have hr_eq : (r : ℝ≥0∞) ^ d = ENNReal.ofReal ((r : ℝ) ^ d) := by
            rw [← ENNReal.coe_rpow_of_nonneg r hd_pos.le, ← ENNReal.ofReal_coe_nnreal]
            rfl
          have hdiam_eq : ediam (t n) ^ d = ENNReal.ofReal ((ediam (t n)).toReal ^ d) := by
            rw [← hdiam_coe, ← ENNReal.coe_rpow_of_nonneg diamNN hd_pos.le,
              ← ENNReal.ofReal_coe_nnreal]
            rfl
          rw [hr_eq, hdiam_eq, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg d) (NNReal.coe_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hr_lt
      · exact ⟨none, by simp [not_nonempty_iff_eq_empty.mp hne], by simp⟩
    choose c hc_cov hc_le using hex_ball
    refine (iInf₂_le c (ht.trans (iUnion_mono fun n ↦ hc_cov n))).trans ?_
    refine (tsum_le_tsum hc_le).trans ?_
    rw [Summable.tsum_add (CompleteLattice.summable (α := ℝ≥0∞))
      (CompleteLattice.summable (α := ℝ≥0∞))]
    exact add_le_add_right hδ_sum.le _
  · rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    obtain ⟨y₀, hy₀⟩ := hSne
    obtain ⟨R, hSR⟩ := hS_bdd.subset_closedBall y₀
    let Rnn : ℝ≥0 := ⟨max R 0 + 1, add_nonneg (le_max_right R 0) zero_le_one⟩
    have hcov : S ⊆ Metric.ball y₀ (Rnn : ℝ) := hSR.trans
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)))
    have hball_le : ballHausdorffContent 0 S ≤ 1 := by
      refine iInf₂_le_of_le (fun n ↦ if n = 0 then some (y₀, Rnn) else none) ?_ ?_
      · refine hcov.trans (subset_iUnion_of_subset 0 ?_)
        simp
      · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
        simp
    refine hball_le.trans (le_iInf₂ fun t ht ↦ ?_)
    obtain ⟨k, hyt⟩ := mem_iUnion.mp (ht hy₀)
    exact le_trans (by rw [iSup_pos ⟨y₀, hyt⟩, ENNReal.rpow_zero])
      (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ)) k)

/-- For every $d \ge 0$, `ballHausdorffContent d S = 0` if and only if
`hausdorffContent d S = 0`. -/
theorem ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero {Y : Type*} [MetricSpace Y]
    {d : ℝ} (hd : 0 ≤ d) (S : Set Y) :
    ballHausdorffContent d S = 0 ↔ hausdorffContent d S = 0 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [ballHausdorffContent_zero_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · intro h0
      by_contra hne
      obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ hausdorffContent 0 S := le_iInf₂ fun t ht ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (ht hy)
        exact le_trans (by rw [iSup_pos ⟨y, hk⟩, ENNReal.rpow_zero])
          (le_tsum (fun m ↦ ⨆ _ : (t m).Nonempty, ediam (t m) ^ (0 : ℝ)) k)
      rw [h0] at h1
      exact absurd h1 (by simp)
  · refine ⟨fun h0 ↦ nonpos_iff_eq_zero.mp ?_, fun h0 ↦ nonpos_iff_eq_zero.mp ?_⟩
    · exact (hausdorffContent_le_two_pow_mul_ballHausdorffContent hd S).trans_eq (by simp [h0])
    · exact (ballHausdorffContent_le_hausdorffContent S (Or.inl hd_pos)).trans_eq h0

/-- In any Borel metric space, `ballHausdorffContent d S = 0` if and only if `μH[d] S = 0` for
every $d \ge 0$. -/
theorem ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {d : ℝ} (hd : 0 ≤ d) (S : Set Y) :
    ballHausdorffContent d S = 0 ↔ μH[d] S = 0 :=
  (ballHausdorffContent_eq_zero_iff_hausdorffContent_eq_zero hd S).trans
    (hausdorffMeasure_eq_zero_iff_hausdorffContent_eq_zero hd S).symm

/-- For every $d > 0$, any singleton in a metric space has $d$-dimensional open-ball Hausdorff
content equal to $0$. -/
theorem ballHausdorffContent_singleton_of_pos {Y : Type*} [MetricSpace Y]
    {d : ℝ} (hd : 0 < d) (y : Y) :
    ballHausdorffContent d ({y} : Set Y) = 0 := by
  have hle : ballHausdorffContent d ({y} : Set Y) ≤ hausdorffContent d ({y} : Set Y) :=
    ballHausdorffContent_le_hausdorffContent ({y} : Set Y) (Or.inl hd)
  have hhc : hausdorffContent d ({y} : Set Y) = 0 := by
    refine nonpos_iff_eq_zero.mp
      ((iInf₂_le (fun n : ℕ ↦ if n = 0 then ({y} : Set Y) else ∅) ?_).trans ?_)
    · intro z hz
      exact mem_iUnion.mpr ⟨0, by simpa using hz⟩
    · rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
      simp [ENNReal.zero_rpow_of_pos hd]
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hhc)

/-- Global $K$-Lipschitz maps scale `ballHausdorffContent d` by at most $K^d$ for every
$d \ge 0$. -/
theorem lipschitzWith_ballHausdorffContent_image_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {d : ℝ} (hd : 0 ≤ d) (S : Set X) :
    ballHausdorffContent d (f '' S) ≤ (K : ℝ≥0∞) ^ d * ballHausdorffContent d S := by
  rcases eq_or_ne K 0 with rfl | hK0
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have himg : f '' S = {f x₀} := by
        ext y; refine ⟨?_, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
        rintro ⟨x, _, rfl⟩
        exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp (by simpa using hf x x₀))
      rw [himg]
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simpa using ballHausdorffContent_nonempty_zero ⟨x₀, hx₀⟩
      · simp [ballHausdorffContent_singleton_of_pos hd_pos, ENNReal.zero_rpow_of_pos hd_pos]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have hK_top : (K : ℝ≥0∞) ^ d ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top
    have hK_zero : (K : ℝ≥0∞) ^ d ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)) ENNReal.coe_ne_top).ne'
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hK_zero) (Or.inl hK_top),
      ballHausdorffContent_def]
    refine le_iInf₂ fun c hc ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hK_zero) (Or.inl hK_top), mul_comm]
    let c' : ℕ → Option (Y × ℝ≥0) := fun i ↦ (c i).map fun p ↦ (f p.1, K * p.2)
    have hc' : f '' S ⊆ ⋃ i, Option.elim (c' i) ∅ fun p ↦ Metric.ball p.1 p.2 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      cases hci : c i with
      | none => simp [hci] at hi
      | some p =>
        simp only [c', hci, Option.map_some, Option.elim_some, Metric.mem_ball] at hi ⊢
        exact (hf.dist_le_mul x p.1).trans_lt (mul_lt_mul_of_pos_left hi hK_pos)
    refine (iInf₂_le c' hc').trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    cases hci : c i with
    | none => simp [c', hci]
    | some p =>
      simp only [c', hci, Option.map_some, Option.elim_some, ENNReal.coe_mul]
      exact (ENNReal.mul_rpow_of_nonneg _ _ hd).le

/-- Maps $K$-Lipschitz on a subset $S \subseteq X$ into $\mathbb{R}$ scale
`ballHausdorffContent d S` by at most $K^d$ for every $d \ge 0$. -/
theorem lipschitzOnWith_ballHausdorffContent_image_le_real {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {f : X → ℝ} {S : Set X} (hf : LipschitzOnWith K f S) {d : ℝ} (hd : 0 ≤ d) :
    ballHausdorffContent d (f '' S) ≤ (K : ℝ≥0∞) ^ d * ballHausdorffContent d S := by
  obtain ⟨F, hF, hFS⟩ := hf.extend_real
  have himg : f '' S = F '' S := Set.image_congr hFS
  rw [himg]
  exact lipschitzWith_ballHausdorffContent_image_le hF hd S

/-- Volumetric lower bound: in $\mathbb{R}^m$, every open ball of radius $\rho > 0$ satisfies
$\rho^m \le \mathcal{H}^m_{\infty,\mathrm{ball}}(B(y_0, \rho))$. -/
theorem rpow_le_ballHausdorffContent_ball {m : ℕ} (y₀ : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (ρ ^ m) ≤ ballHausdorffContent (m : ℝ) (Metric.ball y₀ ρ) := by
  cases m with
  | zero =>
    simpa using ballHausdorffContent_nonempty_zero ⟨y₀, Metric.mem_ball_self hρ⟩
  | succ k =>
    let m := k + 1
    let ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin m)) one_pos).ne'
    have hωtop : ω ≠ ⊤ := measure_ball_lt_top.ne
    rw [ballHausdorffContent_def]
    refine le_iInf₂ fun c hc ↦ ?_
    rw [← ENNReal.mul_le_mul_iff_right hω0 hωtop]
    have hvol_ball : ω * ENNReal.ofReal (ρ ^ m) = volume (Metric.ball y₀ ρ) := by
      rw [Measure.addHaar_ball volume y₀ hρ.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hρ.le, mul_comm]
    rw [hvol_ball]
    refine (measure_mono hc).trans ((measure_iUnion_le _).trans ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    cases hci : c i with
    | none => simp
    | some p =>
      simp only [Option.elim_some, ENNReal.rpow_natCast]
      have hball : volume (Metric.ball p.1 (p.2 : ℝ)) = ω * (p.2 : ℝ≥0∞) ^ (k + 1) := by
        rw [Measure.addHaar_ball volume p.1 (NNReal.coe_nonneg p.2),
          finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (NNReal.coe_nonneg p.2), ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hball.le

/-- Comparison between open-ball Hausdorff content and normalized Euclidean Hausdorff measure
`μHE[m]` on $\mathbb{R}^m$. -/
theorem ballHausdorffContent_le_mul_euclideanHausdorffMeasure {m : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    ballHausdorffContent (m : ℝ) S ≤
      ((2 : ℝ≥0∞) ^ m / volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)) * μHE[m] S := by
  cases m with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · obtain rfl : x₀ = 0 := Subsingleton.elim x₀ 0
      have h1 : ballHausdorffContent (0 : ℝ) S ≤ 1 := by
        refine (ballHausdorffContent_le_sum_finset 0
          (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 0))) (fun _ ↦ 1) ?_).trans (by simp)
        intro y _
        obtain rfl : y = 0 := Subsingleton.elim y 0
        exact mem_iUnion.mpr ⟨0, Metric.mem_ball_self zero_lt_one⟩
      have hS_eq : S = Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
        ext y
        obtain rfl : y = 0 := Subsingleton.elim y 0
        simp [hx₀]
      have hμ : μHE[0] S = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
        rw [hS_eq, EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0]
      have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) ≠ 0 :=
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 0)) one_pos).ne'
      have hvtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      rw [hμ, pow_zero, one_div, ENNReal.inv_mul_cancel hv0 hvtop]
      simpa using h1
  | succ k =>
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hle1 : ballHausdorffContent ((k + 1 : ℕ) : ℝ) S ≤ μH[((k + 1 : ℕ) : ℝ)] S :=
      (ballHausdorffContent_le_hausdorffContent S (Or.inl hm_pos)).trans
        (hausdorffContent_le_hausdorffMeasure ((k + 1 : ℕ) : ℝ) S)
    have h_eq : μHE[k + 1] S =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) / (2 : ℝ≥0∞) ^ (k + 1)) *
          μH[((k + 1 : ℕ) : ℝ)] S := by
      rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (k + 1), _root_.smul_apply,
        smul_eq_mul]
    rw [h_eq, ← mul_assoc]
    have hdiv : ((2 : ℝ≥0∞) ^ (k + 1) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) /
          (2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      have h20 : (2 : ℝ≥0∞) ^ (k + 1) ≠ 0 := by simp
      have h2top : (2 : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≠ 0 :=
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (k + 1))) one_pos).ne'
      have hvtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      calc ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))⁻¹ *
              (2 : ℝ≥0∞) ^ (k + 1)) *
            (((2 : ℝ≥0∞) ^ (k + 1))⁻¹ *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
          = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))⁻¹ *
              (((2 : ℝ≥0∞) ^ (k + 1) * ((2 : ℝ≥0∞) ^ (k + 1))⁻¹) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) := by ring
        _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))⁻¹ *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
              rw [ENNReal.mul_inv_cancel h20 h2top, one_mul]
        _ = 1 := ENNReal.inv_mul_cancel hv0 hvtop
    rw [hdiv, one_mul]
    exact hle1

end MetricComparison

end MeasureTheory
