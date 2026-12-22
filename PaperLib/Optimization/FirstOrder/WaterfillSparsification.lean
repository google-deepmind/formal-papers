module

public import PaperLib.Optimization.FirstOrder.StochasticSparsification
public import PaperLib.Optimization.FirstOrder.WaterfillThreshold

/-!
# Water-Filling Optimality and Tail Variance for Stochastic Sparsification

Karush–Kuhn–Tucker (KKT) optimality, uniqueness, exact saturated/unsaturated tail variance,
unclipped closed-form scaling, universal Cauchy–Schwarz variance lower bounds, measure-theoretic
moment bridges, and concrete three-coordinate separation witnesses for variance-optimal
coordinatewise stochastic sparsification over a finite index type `ι` (proved under standard Lean
axioms):

- **Global KKT optimality and uniqueness**: `Optimization.optimalSparsifyProb` globally minimizes
  `Optimization.sparsifyVarianceObj` over all feasible sampling allocations
  (`Optimization.sparsifyVarianceObj_optimalSparsifyProb_le`), uniquely on the active support of
  `g` (`Optimization.eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq_of_ne_zero`) and globally on
  `ι` whenever `K ≤ |supp(g)|` (`Optimization.eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq`).
- **Exact saturated/unsaturated tail variance**: in the water-filling regime `0 < K < |supp(g)|`,
  partitioning `supp(g)` into saturated coordinates `waterfillThreshold g K ≤ |g i|` and
  unsaturated coordinates `0 < |g i| < waterfillThreshold g K` yields the exact closed form
  `Optimization.sparsifyVarianceObj_optimalSparsifyProb_eq_tail`.
- **Unclipped regime and universal lower bound**: when `∀ i, K * |g i| ≤ ∑ j, |g j|`, the clipped
  allocation reduces to proportional $\ell_1$ sampling with variance controlled by
  `Optimization.sparsifyShapeFactor`
  (`Optimization.sparsifyVarianceObj_optimalSparsifyProb_of_unclipped`), which furnishes a
  universal Cauchy–Schwarz lower bound for all feasible allocations
  (`Optimization.unclipped_variance_le_sparsifyVarianceObj`).
- **Measure-theoretic bridges and concrete `Fin 3` witnesses**: direct specialization to Bochner
  expectations under `Optimization.bernoulliMaskLaw` on `EuclideanSpace ℝ ι`
  (`Optimization.integral_norm_sq_stochasticSparsify_sub_optimalSparsifyProb_le`,
  `Optimization.integral_stochasticSparsify_optimalSparsifyProb`,
  `Optimization.integral_card_sparseEncode_optimalSparsifyProb`) and explicit `Fin 3` witnesses
  exhibiting active saturation and strict separation from both uniform sampling and the unclipped
  lower bound (`Optimization.exists_finThree_optimalSparsifyProb_witness`,
  `Optimization.exists_finThree_clipped_strictly_gt_unclipped`).

## Main declarations

- `Optimization.sparsifyVarianceObj_optimalSparsifyProb_le`,
  `Optimization.eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq_of_ne_zero`,
  `Optimization.eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq`.
- `Optimization.sparsifyVarianceObj_optimalSparsifyProb_eq_tail`.
- `Optimization.sparsifyVarianceObj_optimalSparsifyProb_of_unclipped`,
  `Optimization.unclipped_variance_le_sparsifyVarianceObj`.
- `Optimization.integral_norm_sq_stochasticSparsify_sub_optimalSparsifyProb_le`,
  `Optimization.integral_stochasticSparsify_optimalSparsifyProb`,
  `Optimization.integral_card_sparseEncode_optimalSparsifyProb`.
- `Optimization.exists_finThree_optimalSparsifyProb_witness`,
  `Optimization.exists_finThree_clipped_strictly_gt_unclipped`.

## References

* Maojun Zhang, Yang Li, Dongzhu Liu, Richeng Jin, Guangxu Zhu, et al., *Joint Compression and
  Deadline Optimization for Wireless Federated Learning*, arXiv:2305.03969 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace Optimization

private lemma sum_filter_ne_zero {ι : Type*} [Fintype ι] (g : ι → ℝ) (f : ι → ℝ)
    (hf0 : ∀ i, g i = 0 → f i = 0) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), f i = ∑ i : ι, f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hf0 i (not_not.mp (Finset.mem_filter.mp hi).2)
  rw [h0, add_zero]

private lemma clippedAbsSum_eq_sum_filter {ι : Type*} [Fintype ι] (g : ι → ℝ) (lam : ℝ) :
    clippedAbsSum g lam =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), min (|g i| / lam) 1 := by
  rw [clippedAbsSum_def]
  exact (sum_filter_ne_zero g (fun i ↦ min (|g i| / lam) 1) fun i hi ↦ by simp [hi]).symm

private lemma optimalSparsifyProb_apply_of_card_le {ι : Type*} [Fintype ι] {g : ι → ℝ} {K : ℝ}
    (hle : ((Finset.univ.filter (fun j ↦ g j ≠ 0)).card : ℝ) ≤ K) {i : ι} (hgi : g i ≠ 0) :
    optimalSparsifyProb g K i = 1 := by
  rw [optimalSparsifyProb_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hgi),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]

/-! ### 1. Global KKT Optimality and Uniqueness -/

section KKTOptimality

variable {ι : Type*} [Fintype ι]

private lemma inv_sub_inv_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ - y⁻¹ = -(y ^ 2)⁻¹ * (x - y) + (x - y) ^ 2 / (x * y ^ 2) := by
  field_simp
  ring

private lemma kkt_pointwise_bound {g_i lam p p_star : ℝ} (hgi : g_i ≠ 0) (hlam : 0 < lam)
    (hp_star_def : p_star = min (|g_i| / lam) 1) (hp : 0 < p) (hp1 : p ≤ 1) :
    g_i ^ 2 * (p⁻¹ - 1) - g_i ^ 2 * (p_star⁻¹ - 1) ≥
      -lam ^ 2 * (p - p_star) + g_i ^ 2 * (p - p_star) ^ 2 / (p * p_star ^ 2) := by
  have hp_star_pos : 0 < p_star := by
    rw [hp_star_def]
    exact lt_min (div_pos (abs_pos.mpr hgi) hlam) zero_lt_one
  have hid : g_i ^ 2 * (p⁻¹ - 1) - g_i ^ 2 * (p_star⁻¹ - 1) =
      -(g_i ^ 2 / p_star ^ 2) * (p - p_star) + g_i ^ 2 * (p - p_star) ^ 2 / (p * p_star ^ 2) := by
    rw [show g_i ^ 2 * (p⁻¹ - 1) - g_i ^ 2 * (p_star⁻¹ - 1) = g_i ^ 2 * (p⁻¹ - p_star⁻¹) by ring,
      inv_sub_inv_eq hp.ne' hp_star_pos.ne']
    ring
  rw [hid]
  suffices hlin : -lam ^ 2 * (p - p_star) ≤ -(g_i ^ 2 / p_star ^ 2) * (p - p_star) by linarith
  rcases le_or_gt (|g_i| / lam) 1 with hle | hgt
  · have hp_star_eq : p_star = |g_i| / lam := hp_star_def.trans (min_eq_left hle)
    have hcoeff : g_i ^ 2 / p_star ^ 2 = lam ^ 2 := by
      rw [hp_star_eq]
      field_simp [hgi, hlam.ne']
      rw [sq_abs]
    rw [hcoeff]
  · have hp_star_eq : p_star = 1 := hp_star_def.trans (min_eq_right hgt.le)
    rw [hp_star_eq, one_pow, div_one]
    have hlam_lt : lam < |g_i| := (one_lt_div hlam).mp hgt
    have hsq_le : lam ^ 2 ≤ g_i ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg g_i]) hlam_lt.le
    have hsub_nonpos : p - 1 ≤ 0 := sub_nonpos.mpr hp1
    nlinarith

/-- **Global KKT optimality of `Optimization.optimalSparsifyProb`**: for any vector `g : ι → ℝ`,
any budget `K : ℝ`, and any feasible probabilities `p` (`0 ≤ p i ≤ 1`, `g i ≠ 0 → 0 < p i`,
`∑ i, p i ≤ K`), `optimalSparsifyProb g K` minimizes `sparsifyVarianceObj g`. -/
theorem sparsifyVarianceObj_optimalSparsifyProb_le (g : ι → ℝ) (K : ℝ) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_sum : ∑ i, p i ≤ K) :
    sparsifyVarianceObj g (optimalSparsifyProb g K) ≤ sparsifyVarianceObj g p := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  by_cases hg : g = 0
  · subst hg
    simp [sparsifyVarianceObj_def]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
    have hK_pos : 0 < K := by
      have hp_i₀ : 0 < p i₀ := hp_pos i₀ hi₀
      have hle : p i₀ ≤ ∑ i : ι, p i :=
        Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ i₀)
      exact hp_i₀.trans_le (hle.trans hp_sum)
    rcases le_or_gt (S.card : ℝ) K with hle | hlt
    · have hopt0 : sparsifyVarianceObj g (optimalSparsifyProb g K) = 0 := by
        rw [sparsifyVarianceObj_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [optimalSparsifyProb_apply_of_card_le hle hgi]
        simp
      rw [hopt0]
      exact sparsifyVarianceObj_nonneg hp_pos hp1
    · let lam := waterfillThreshold g K
      have hlam_pos : 0 < lam := waterfillThreshold_pos hg hK_pos
      have hsum_opt_S : ∑ i ∈ S, optimalSparsifyProb g K i = K := by
        rw [sum_filter_ne_zero g (optimalSparsifyProb g K)
          (fun i hi ↦ optimalSparsifyProb_apply_of_eq_zero K hi),
          sum_optimalSparsifyProb_eq_min g hK_pos.le, min_eq_left hlt.le]
      have hsum_p_S : ∑ i ∈ S, p i ≤ K :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ hp0 i).trans hp_sum
      have hpw : ∀ i ∈ S,
          -lam ^ 2 * (p i - optimalSparsifyProb g K i) ≤
            g i ^ 2 * ((p i)⁻¹ - 1) - g i ^ 2 * ((optimalSparsifyProb g K i)⁻¹ - 1) := by
        intro i hi
        have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hpi : 0 < p i := hp_pos i hgi
        have hquad_nonneg : 0 ≤ g i ^ 2 * (p i - optimalSparsifyProb g K i) ^ 2 /
            (p i * (optimalSparsifyProb g K i) ^ 2) := by positivity
        have hkkt := kkt_pointwise_bound hgi hlam_pos
          (optimalSparsifyProb_apply_of_lt_card g hlt i) hpi (hp1 i)
        linarith
      have hsum_le : ∑ i ∈ S, (-lam ^ 2 * (p i - optimalSparsifyProb g K i)) ≤
          sparsifyVarianceObj g p - sparsifyVarianceObj g (optimalSparsifyProb g K) := by
        rw [sparsifyVarianceObj_def, sparsifyVarianceObj_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum hpw
      have hbudget_nonneg : 0 ≤ ∑ i ∈ S, (-lam ^ 2 * (p i - optimalSparsifyProb g K i)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_opt_S]
        have : -lam ^ 2 * (∑ i ∈ S, p i - K) = lam ^ 2 * (K - ∑ i ∈ S, p i) := by ring
        rw [this]
        exact mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hsum_p_S)
      linarith

/-- **Active-support uniqueness of `Optimization.optimalSparsifyProb`**: any feasible allocation
`p` achieving the optimal variance equals `optimalSparsifyProb g K` on every coordinate `i` with
`g i ≠ 0`. -/
theorem eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq_of_ne_zero (g : ι → ℝ) (K : ℝ)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_sum : ∑ i, p i ≤ K)
    (heq : sparsifyVarianceObj g p = sparsifyVarianceObj g (optimalSparsifyProb g K))
    {i : ι} (hgi : g i ≠ 0) :
    p i = optimalSparsifyProb g K i := by
  let S := Finset.univ.filter (fun j ↦ g j ≠ 0)
  have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
  have hg : g ≠ 0 := Function.ne_iff.mpr ⟨i, hgi⟩
  have hK_pos : 0 < K := by
    have hp_i : 0 < p i := hp_pos i hgi
    have hle : p i ≤ ∑ j : ι, p j :=
      Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
    exact hp_i.trans_le (hle.trans hp_sum)
  rcases le_or_gt (S.card : ℝ) K with hle | hlt
  · have hopt0 : sparsifyVarianceObj g (optimalSparsifyProb g K) = 0 := by
      rw [sparsifyVarianceObj_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
      rw [optimalSparsifyProb_apply_of_card_le hle hgj]
      simp
    have hsum0 : ∑ j ∈ S, g j ^ 2 * ((p j)⁻¹ - 1) = 0 := by
      rw [← sparsifyVarianceObj_def]
      exact heq.trans hopt0
    have hterm0 : g i ^ 2 * ((p i)⁻¹ - 1) = 0 := by
      refine Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ ?_) |>.mp hsum0 i hi_mem
      have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((one_le_inv₀ (hp_pos j hgj)).mpr (hp1 j)))
    rcases mul_eq_zero.mp hterm0 with hg0 | hinv0
    · exact absurd (sq_eq_zero_iff.mp hg0) hgi
    · have hp_eq_one : p i = 1 := inv_eq_one.mp (sub_eq_zero.mp hinv0)
      rw [hp_eq_one, optimalSparsifyProb_apply_of_card_le hle hgi]
  · let lam := waterfillThreshold g K
    have hlam_pos : 0 < lam := waterfillThreshold_pos hg hK_pos
    have hsum_opt_S : ∑ j ∈ S, optimalSparsifyProb g K j = K := by
      rw [sum_filter_ne_zero g (optimalSparsifyProb g K)
        (fun j hj ↦ optimalSparsifyProb_apply_of_eq_zero K hj),
        sum_optimalSparsifyProb_eq_min g hK_pos.le, min_eq_left hlt.le]
    have hsum_p_S : ∑ j ∈ S, p j ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ ↦ hp0 j).trans hp_sum
    let q : ι → ℝ := fun j ↦
      g j ^ 2 * (p j - optimalSparsifyProb g K j) ^ 2 / (p j * (optimalSparsifyProb g K j) ^ 2)
    have hq_nonneg : ∀ j ∈ S, 0 ≤ q j := by
      intro j hj
      have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hpj : 0 < p j := hp_pos j hgj
      dsimp [q]
      positivity
    have hpw : ∀ j ∈ S,
        -lam ^ 2 * (p j - optimalSparsifyProb g K j) + q j ≤
          g j ^ 2 * ((p j)⁻¹ - 1) - g j ^ 2 * ((optimalSparsifyProb g K j)⁻¹ - 1) := by
      intro j hj
      have hgj : g j ≠ 0 := (Finset.mem_filter.mp hj).2
      exact kkt_pointwise_bound hgj hlam_pos (optimalSparsifyProb_apply_of_lt_card g hlt j)
        (hp_pos j hgj) (hp1 j)
    have hsum_le : ∑ j ∈ S, (-lam ^ 2 * (p j - optimalSparsifyProb g K j) + q j) ≤ 0 := by
      have hdiff :
          sparsifyVarianceObj g p - sparsifyVarianceObj g (optimalSparsifyProb g K) = 0 :=
        sub_eq_zero.mpr heq
      rw [sparsifyVarianceObj_def, sparsifyVarianceObj_def, ← Finset.sum_sub_distrib] at hdiff
      exact (Finset.sum_le_sum hpw).trans_eq hdiff
    have hbudget_nonneg : 0 ≤ ∑ j ∈ S, (-lam ^ 2 * (p j - optimalSparsifyProb g K j)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_opt_S]
      have : -lam ^ 2 * (∑ j ∈ S, p j - K) = lam ^ 2 * (K - ∑ j ∈ S, p j) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hsum_p_S)
    rw [Finset.sum_add_distrib] at hsum_le
    have hsum_q_nonpos : ∑ j ∈ S, q j ≤ 0 := by linarith
    have hsum_q_zero : ∑ j ∈ S, q j = 0 :=
      le_antisymm hsum_q_nonpos (Finset.sum_nonneg hq_nonneg)
    have hqi_zero : q i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hq_nonneg).mp hsum_q_zero i hi_mem
    have hp_i : 0 < p i := hp_pos i hgi
    have hopt_i : 0 < optimalSparsifyProb g K i :=
      optimalSparsifyProb_pos_of_ne_zero g hK_pos hgi
    have hden_ne : p i * (optimalSparsifyProb g K i) ^ 2 ≠ 0 := by positivity
    have hnum_zero : g i ^ 2 * (p i - optimalSparsifyProb g K i) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hqi_zero).resolve_right hden_ne
    rcases mul_eq_zero.mp hnum_zero with hg0 | hsub0
    · exact absurd (sq_eq_zero_iff.mp hg0) hgi
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub0)

/-- **Global uniqueness of `Optimization.optimalSparsifyProb`** whenever `K ≤ |supp(g)|`:
any feasible allocation `p` achieving the optimal variance equals `optimalSparsifyProb g K` on all
coordinates `i : ι`. -/
theorem eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq (g : ι → ℝ) {K : ℝ}
    (hK : K ≤ ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ))
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_sum : ∑ i, p i ≤ K)
    (heq : sparsifyVarianceObj g p = sparsifyVarianceObj g (optimalSparsifyProb g K)) :
    p = optimalSparsifyProb g K := by
  classical
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  have hp_on_S : ∀ i ∈ S, p i = optimalSparsifyProb g K i := fun i hi ↦
    eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq_of_ne_zero g K hp0 hp1 hp_pos hp_sum heq
      (Finset.mem_filter.mp hi).2
  have hsum_S : ∑ i ∈ S, p i = K := by
    rw [Finset.sum_congr rfl hp_on_S]
    rcases eq_or_lt_of_le hK with hK_eq | hK_lt
    · have hcongr : ∑ i ∈ S, optimalSparsifyProb g K i = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact optimalSparsifyProb_apply_of_card_le hK_eq.symm.le hgi
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, ← hK_eq]
    · by_cases hS : S.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hS
        have hK_pos : 0 < K := by
          have hp_i₀ : 0 < p i₀ := hp_pos i₀ (Finset.mem_filter.mp hi₀).2
          exact hp_i₀.trans_le
            ((Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ i₀)).trans hp_sum)
        rw [sum_filter_ne_zero g (optimalSparsifyProb g K)
          (fun i hi ↦ optimalSparsifyProb_apply_of_eq_zero K hi),
          sum_optimalSparsifyProb_eq_min g hK_pos.le, min_eq_left hK_lt.le]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hK_nonneg : 0 ≤ K := (Finset.sum_nonneg fun i _ ↦ hp0 i).trans hp_sum
        have hK_zero : K = 0 := le_antisymm (by simpa [S, hS] using hK) hK_nonneg
        simp [S, hS, hK_zero]
  have hsum_Sc : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), p i = 0 := by
    have hsplit : ∑ i : ι, p i =
        ∑ i ∈ S, p i + ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), p i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0) p).symm
    have hle0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), p i ≤ 0 := by linarith
    exact le_antisymm hle0 (Finset.sum_nonneg fun i _ ↦ hp0 i)
  ext i
  by_cases hgi : g i = 0
  · rw [optimalSparsifyProb_apply_of_eq_zero K hgi]
    have hi_Sc : i ∈ Finset.univ.filter (fun j ↦ ¬g j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_not.mpr hgi⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp0 j)).mp hsum_Sc i hi_Sc
  · exact hp_on_S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)

end KKTOptimality

/-! ### 2. Tail Variance Formula, Unclipped Regime, Lower Bound, and Measure Bridges -/

section TailAndUnclipped

variable {ι : Type*} [Fintype ι]

/-- **Exact tail variance formula**: in the water-filling regime `0 < K < |supp(g)|`, splitting
the active support into saturated indices `S_sat = {i | waterfillThreshold g K ≤ |g i|}` and
unsaturated indices `U = {i | 0 < |g i| ∧ |g i| < waterfillThreshold g K}` yields
`sparsifyVarianceObj g (optimalSparsifyProb g K) =
  (∑ i ∈ U, |g i|) ^ 2 / (K - S_sat.card) - ∑ i ∈ U, g i ^ 2`. -/
theorem sparsifyVarianceObj_optimalSparsifyProb_eq_tail (g : ι → ℝ) {K : ℝ}
    (hK0 : 0 < K) (hK1 : K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ)) :
    let lam := waterfillThreshold g K
    let S_sat := Finset.univ.filter (fun i ↦ lam ≤ |g i|)
    let U := Finset.univ.filter (fun i ↦ 0 < |g i| ∧ |g i| < lam)
    sparsifyVarianceObj g (optimalSparsifyProb g K) =
      (∑ i ∈ U, |g i|) ^ 2 / (K - (S_sat.card : ℝ)) - ∑ i ∈ U, g i ^ 2 := by
  classical
  intro lam S_sat U
  have hlam_pos : 0 < lam := by
    have hg : g ≠ 0 := by
      intro hg0
      have hcard0 : ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) = 0 := by
        simp [hg0]
      linarith
    exact waterfillThreshold_pos hg hK0
  have hpart : Finset.univ.filter (fun i ↦ g i ≠ 0) = S_sat ∪ U := by
    ext i
    simp only [S_sat, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ← abs_pos]
    constructor
    · intro hpos
      rcases le_or_gt lam |g i| with hle | hlt
      · exact Or.inl hle
      · exact Or.inr ⟨hpos, hlt⟩
    · rintro (hle | ⟨hpos, _⟩)
      · exact hlam_pos.trans_le hle
      · exact hpos
  have hdisj : Disjoint S_sat U := by
    rw [Finset.disjoint_left]
    intro i hiS hiU
    have h1 : lam ≤ |g i| := (Finset.mem_filter.mp hiS).2
    have h2 : |g i| < lam := (Finset.mem_filter.mp hiU).2.2
    linarith
  have hbudget : K = (S_sat.card : ℝ) + (∑ i ∈ U, |g i|) / lam := by
    have hclip : clippedAbsSum g lam = K := clippedAbsSum_waterfillThreshold g hK0 hK1
    rw [clippedAbsSum_eq_sum_filter, hpart, Finset.sum_union hdisj] at hclip
    have hsat_sum : ∑ i ∈ S_sat, min (|g i| / lam) 1 = (S_sat.card : ℝ) := by
      have hc : ∑ i ∈ S_sat, min (|g i| / lam) 1 = ∑ _i ∈ S_sat, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ min_eq_right ?_
        exact (one_le_div hlam_pos).mpr (Finset.mem_filter.mp hi).2
      simpa using hc
    have hU_sum : ∑ i ∈ U, min (|g i| / lam) 1 = (∑ i ∈ U, |g i|) / lam := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ min_eq_left ?_
      exact (div_le_one hlam_pos).mpr (Finset.mem_filter.mp hi).2.2.le
    rw [hsat_sum, hU_sum] at hclip
    exact hclip.symm
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard_eq : (Finset.univ.filter (fun i ↦ g i ≠ 0)).card = S_sat.card := by
      rw [hpart, hemp, Finset.union_empty]
    have hK_eq : K = (S_sat.card : ℝ) := by
      rw [hbudget, hemp, Finset.sum_empty, zero_div, add_zero]
    linarith [show ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) = (S_sat.card : ℝ) from
      by exact_mod_cast hcard_eq]
  have hsumU_pos : 0 < ∑ i ∈ U, |g i| :=
    Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hU_ne
  have hlam_eq : lam = (∑ i ∈ U, |g i|) / (K - (S_sat.card : ℝ)) := by
    have h1 : K - (S_sat.card : ℝ) = (∑ i ∈ U, |g i|) / lam := by linarith
    rw [h1]
    field_simp [hsumU_pos.ne', hlam_pos.ne']
  rw [sparsifyVarianceObj_def, hpart, Finset.sum_union hdisj]
  have hvar_sat : ∑ i ∈ S_sat, g i ^ 2 * ((optimalSparsifyProb g K i)⁻¹ - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [optimalSparsifyProb_apply_of_lt_card g hK1,
      min_eq_right ((one_le_div hlam_pos).mpr (Finset.mem_filter.mp hi).2)]
    simp
  have hvar_U : ∑ i ∈ U, g i ^ 2 * ((optimalSparsifyProb g K i)⁻¹ - 1) =
      lam * (∑ i ∈ U, |g i|) - ∑ i ∈ U, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiU := (Finset.mem_filter.mp hi).2
    rw [optimalSparsifyProb_apply_of_lt_card g hK1,
      min_eq_left ((div_le_one hlam_pos).mpr hiU.2.le)]
    have habs_ne : |g i| ≠ 0 := hiU.1.ne'
    field_simp [habs_ne, hlam_pos.ne']
    rw [← sq_abs]
    ring
  rw [hvar_sat, zero_add, hvar_U, hlam_eq, div_mul_eq_mul_div, ← sq]

/-- **Unclipped regime theorem**: when `g ≠ 0`, `0 < K`, and `∀ i, K * |g i| ≤ ∑ j, |g j|`,
we have `waterfillThreshold g K = (∑ j, |g j|) / K`,
`optimalSparsifyProb g K i = K * |g i| / ∑ j, |g j|`, and for `r = K / |ι|`,
`sparsifyVarianceObj g (optimalSparsifyProb g K) =
  (sparsifyShapeFactor g / r - 1) * ∑ i, g i ^ 2`. -/
theorem sparsifyVarianceObj_optimalSparsifyProb_of_unclipped (g : ι → ℝ) {K : ℝ}
    (hg : g ≠ 0) (hK : 0 < K) (hunclip : ∀ i, K * |g i| ≤ ∑ j : ι, |g j|) :
    waterfillThreshold g K = (∑ j : ι, |g j|) / K ∧
      (∀ i : ι, optimalSparsifyProb g K i = K * |g i| / ∑ j : ι, |g j|) ∧
      sparsifyVarianceObj g (optimalSparsifyProb g K) =
        (sparsifyShapeFactor g / (K / (Fintype.card ι : ℝ)) - 1) * ∑ i : ι, g i ^ 2 := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  let S₁ : ℝ := ∑ j : ι, |g j|
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  have hS₁_pos : 0 < S₁ :=
    lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i₀))
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hlam : waterfillThreshold g K = S₁ / K := by
    rcases lt_or_ge K (S.card : ℝ) with hlt | hle
    · have hclip : clippedAbsSum g (S₁ / K) = K := by
        rw [clippedAbsSum_def]
        have hc : ∑ i : ι, min (|g i| / (S₁ / K)) 1 = ∑ i : ι, |g i| / (S₁ / K) := by
          refine Finset.sum_congr rfl fun i _ ↦ min_eq_left ?_
          rw [div_div_eq_mul_div, mul_comm, div_le_one hS₁_pos]
          exact hunclip i
        rw [hc, ← Finset.sum_div]
        exact div_div_cancel₀ hS₁_pos.ne'
      exact (eq_waterfillThreshold_of_clippedAbsSum_eq g hK hlt (div_pos hS₁_pos hK) hclip).symm
    · rw [waterfillThreshold_def]
      split_ifs with h₁ h₂
      · exact absurd h₁.2 (not_lt_of_ge hle)
      · rfl
      · exact absurd ⟨hS_ne, hK⟩ h₂
  have hK_le_card : K ≤ (S.card : ℝ) := by
    have hsum_unclip : ∑ i ∈ S, K * |g i| ≤ ∑ _i ∈ S, S₁ :=
      Finset.sum_le_sum fun i _ ↦ hunclip i
    have hsum_S : ∑ i ∈ S, |g i| = S₁ :=
      sum_filter_ne_zero g (fun i ↦ |g i|) fun i hi ↦ by simp [hi]
    rw [← Finset.mul_sum, hsum_S, Finset.sum_const, nsmul_eq_mul] at hsum_unclip
    exact le_of_mul_le_mul_right hsum_unclip hS₁_pos
  have hprob : ∀ i : ι, optimalSparsifyProb g K i = K * |g i| / S₁ := by
    intro i
    by_cases hgi : g i = 0
    · simp [hgi]
    · rcases eq_or_lt_of_le hK_le_card with hK_eq | hK_lt
      · have hconst : ∀ j ∈ S, S₁ - K * |g j| = 0 := by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hunclip j)).mp ?_
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have hsum_S : ∑ j ∈ S, |g j| = S₁ :=
            sum_filter_ne_zero g (fun j ↦ |g j|) fun j hj ↦ by simp [hj]
          rw [hsum_S, ← hK_eq, sub_self]
        have hi_eq : S₁ - K * |g i| = 0 :=
          hconst i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
        have hdiv_one : K * |g i| / S₁ = 1 :=
          (div_eq_one_iff_eq hS₁_pos.ne').mpr (sub_eq_zero.mp hi_eq).symm
        rw [optimalSparsifyProb_apply_of_card_le hK_eq.symm.le hgi, hdiv_one]
      · rw [optimalSparsifyProb_apply_of_lt_card g hK_lt i, hlam]
        have hle1 : |g i| / (S₁ / K) ≤ 1 := by
          rw [div_div_eq_mul_div, mul_comm, div_le_one hS₁_pos]
          exact hunclip i
        rw [min_eq_left hle1, div_div_eq_mul_div, mul_comm]
  refine ⟨hlam, hprob, ?_⟩
  rw [sparsifyVarianceObj_def]
  have hcongr : ∑ i ∈ S, g i ^ 2 * ((optimalSparsifyProb g K i)⁻¹ - 1) =
      ∑ i : ι, (S₁ * |g i| / K - g i ^ 2) := by
    have hcongr_S : ∑ i ∈ S, g i ^ 2 * ((optimalSparsifyProb g K i)⁻¹ - 1) =
        ∑ i ∈ S, (S₁ * |g i| / K - g i ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [hprob i]
      have habs_ne : |g i| ≠ 0 := abs_ne_zero.mpr hgi
      field_simp [hK.ne', hS₁_pos.ne', habs_ne]
      rw [← sq_abs]
      ring
    rw [hcongr_S]
    exact sum_filter_ne_zero g (fun i ↦ S₁ * |g i| / K - g i ^ 2) fun i hi ↦ by simp [hi]
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  change S₁ * S₁ / K - ∑ i : ι, g i ^ 2 =
    (sparsifyShapeFactor g / (K / (Fintype.card ι : ℝ)) - 1) * ∑ i : ι, g i ^ 2
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hsq_pos : 0 < ∑ i : ι, g i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (g i)) (Finset.mem_univ i₀))
  rw [sparsifyShapeFactor_def]
  change S₁ * S₁ / K - ∑ i : ι, g i ^ 2 =
    (S₁ ^ 2 / ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) / (K / (Fintype.card ι : ℝ)) - 1) *
      ∑ i : ι, g i ^ 2
  field_simp [hcard_pos.ne', hsq_pos.ne', hK.ne']

/-- **Universal Cauchy–Schwarz lower bound**: for any `g ≠ 0`, `0 < K`, and any feasible
allocation `p`, the unclipped variance formula gives a universal lower bound
`(sparsifyShapeFactor g / (K / |ι|) - 1) * ∑ i, g i ^ 2 ≤ sparsifyVarianceObj g p`. -/
theorem unclipped_variance_le_sparsifyVarianceObj (g : ι → ℝ) {K : ℝ}
    (hg : g ≠ 0) (hK : 0 < K) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_sum : ∑ i : ι, p i ≤ K) :
    (sparsifyShapeFactor g / (K / (Fintype.card ι : ℝ)) - 1) * ∑ i : ι, g i ^ 2 ≤
      sparsifyVarianceObj g p := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hsq_pos : 0 < ∑ i : ι, g i ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (g i)) (Finset.mem_univ i₀))
  let S₁ : ℝ := ∑ i : ι, |g i|
  have hlhs : (sparsifyShapeFactor g / (K / (Fintype.card ι : ℝ)) - 1) * ∑ i : ι, g i ^ 2 =
      S₁ ^ 2 / K - ∑ i : ι, g i ^ 2 := by
    rw [sparsifyShapeFactor_def]
    change (S₁ ^ 2 / ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) / (K / (Fintype.card ι : ℝ)) - 1) *
        ∑ i : ι, g i ^ 2 = S₁ ^ 2 / K - ∑ i : ι, g i ^ 2
    field_simp [hcard_pos.ne', hsq_pos.ne', hK.ne']
  rw [hlhs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (p i)) (fun i ↦ |g i| / Real.sqrt (p i))
  have hprod_S : ∑ i ∈ S, Real.sqrt (p i) * (|g i| / Real.sqrt (p i)) = S₁ := by
    have hc : ∑ i ∈ S, Real.sqrt (p i) * (|g i| / Real.sqrt (p i)) = ∑ i ∈ S, |g i| := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq_ne : Real.sqrt (p i) ≠ 0 :=
        (Real.sqrt_pos.mpr (hp_pos i (Finset.mem_filter.mp hi).2)).ne'
      exact mul_div_cancel₀ _ hsq_ne
    rw [hc]
    exact sum_filter_ne_zero g (fun i ↦ |g i|) fun i hi ↦ by simp [hi]
  have hsq1_S : ∑ i ∈ S, Real.sqrt (p i) ^ 2 = ∑ i ∈ S, p i := by
    refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp0 i)
  have hsq2_S : ∑ i ∈ S, (|g i| / Real.sqrt (p i)) ^ 2 = ∑ i ∈ S, g i ^ 2 * (p i)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : 0 < p i := hp_pos i (Finset.mem_filter.mp hi).2
    rw [div_pow, sq_abs, Real.sq_sqrt hpi.le, div_eq_mul_inv]
  rw [hprod_S, hsq1_S, hsq2_S] at hcs
  have hsum_p_pos : 0 < ∑ i ∈ S, p i :=
    lt_of_lt_of_le (hp_pos i₀ hi₀)
      (Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩))
  have hsum_p_le : ∑ i ∈ S, p i ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ hp0 i).trans hp_sum
  have hdiv1 : S₁ ^ 2 / K ≤ S₁ ^ 2 / ∑ i ∈ S, p i :=
    div_le_div_of_nonneg_left (sq_nonneg S₁) hsum_p_pos hsum_p_le
  have hdiv2 : S₁ ^ 2 / ∑ i ∈ S, p i ≤ ∑ i ∈ S, g i ^ 2 * (p i)⁻¹ :=
    (div_le_iff₀' hsum_p_pos).mpr hcs
  have hsum_sq_S : ∑ i ∈ S, g i ^ 2 = ∑ i : ι, g i ^ 2 :=
    sum_filter_ne_zero g (fun i ↦ g i ^ 2) fun i hi ↦ by simp [hi]
  have hobj_eq : sparsifyVarianceObj g p = ∑ i ∈ S, g i ^ 2 * (p i)⁻¹ - ∑ i : ι, g i ^ 2 := by
    rw [sparsifyVarianceObj_def, ← hsum_sq_S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith [hdiv1.trans hdiv2]

/-- Probabilistic variance optimality of `Optimization.optimalSparsifyProb` on
`EuclideanSpace ℝ ι`:
`𝔼[‖stochasticSparsify g (optimalSparsifyProb g K) ω - g‖²] ≤ 𝔼[‖stochasticSparsify g p ω - g‖²]`
for every feasible `p`. -/
theorem integral_norm_sq_stochasticSparsify_sub_optimalSparsifyProb_le
    (g : EuclideanSpace ℝ ι) {K : ℝ} (hK : 0 < K) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_sum : ∑ i, p i ≤ K) :
    ∫ ω, ‖stochasticSparsify g (optimalSparsifyProb g K) ω - g‖ ^ 2
        ∂(bernoulliMaskLaw (optimalSparsifyProb g K)) ≤
      ∫ ω, ‖stochasticSparsify g p ω - g‖ ^ 2 ∂(bernoulliMaskLaw p) := by
  classical
  rw [integral_norm_sq_stochasticSparsify_sub g (optimalSparsifyProb_nonneg g K)
      (optimalSparsifyProb_le_one g K) (fun i hgi ↦ optimalSparsifyProb_pos_of_ne_zero g hK hgi),
    integral_norm_sq_stochasticSparsify_sub g hp0 hp1 hp_pos,
    ← sparsifyVarianceObj_def, ← sparsifyVarianceObj_def]
  exact sparsifyVarianceObj_optimalSparsifyProb_le g K hp0 hp1 hp_pos hp_sum

/-- Unbiasedness of `Optimization.stochasticSparsify` under `Optimization.optimalSparsifyProb`
for `0 < K`: `𝔼[stochasticSparsify g (optimalSparsifyProb g K) ω] = g`. -/
theorem integral_stochasticSparsify_optimalSparsifyProb
    (g : EuclideanSpace ℝ ι) {K : ℝ} (hK : 0 < K) :
    ∫ ω, stochasticSparsify g (optimalSparsifyProb g K) ω
        ∂(bernoulliMaskLaw (optimalSparsifyProb g K)) = g :=
  integral_stochasticSparsify g (optimalSparsifyProb_nonneg g K)
    (optimalSparsifyProb_le_one g K) (fun _ hgi ↦ optimalSparsifyProb_pos_of_ne_zero g hK hgi)

/-- Expected encoded support cardinality of `Optimization.stochasticSparsify` under
`Optimization.optimalSparsifyProb` for `0 < K`:
`𝔼[(sparseEncode (stochasticSparsify g (optimalSparsifyProb g K) ω)).card] = min K |supp(g)|`. -/
theorem integral_card_sparseEncode_optimalSparsifyProb [DecidableEq ι]
    (g : EuclideanSpace ℝ ι) {K : ℝ} (hK : 0 < K) :
    ∫ ω, ((sparseEncode (stochasticSparsify g (optimalSparsifyProb g K) ω)).card : ℝ)
        ∂(bernoulliMaskLaw (optimalSparsifyProb g K)) =
      min K ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) := by
  rw [integral_card_sparseEncode_stochasticSparsify g (optimalSparsifyProb_nonneg g K)
    (optimalSparsifyProb_le_one g K) (fun i hgi ↦ optimalSparsifyProb_pos_of_ne_zero g hK hgi)]
  have h1 := sum_optimalSparsifyProb_eq_min g hK.le
  rw [← sum_filter_ne_zero g (optimalSparsifyProb g K)
    (fun i hi ↦ optimalSparsifyProb_apply_of_eq_zero K hi)] at h1
  exact h1

end TailAndUnclipped

/-! ### 3. Concrete `Fin 3` Positive and Separation Witnesses -/

section FinThreeWitnesses

private lemma finThree_witness_supp :
    Finset.univ.filter (fun i : Fin 3 ↦ (![4, 2, 1] : Fin 3 → ℝ) i ≠ 0) = Finset.univ := by
  ext i
  fin_cases i <;> simp

private lemma finThree_witness_var :
    waterfillThreshold (![4, 2, 1] : Fin 3 → ℝ) 2 = 3 ∧
      optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2 = ![1, 2 / 3, 1 / 3] ∧
      sparsifyVarianceObj (![4, 2, 1] : Fin 3 → ℝ)
        (optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2) = 4 := by
  have hK1 : (2 : ℝ) <
      ((Finset.univ.filter (fun i : Fin 3 ↦ (![4, 2, 1] : Fin 3 → ℝ) i ≠ 0)).card : ℝ) := by
    rw [finThree_witness_supp, Finset.card_fin]
    norm_num
  have hclip : clippedAbsSum (![4, 2, 1] : Fin 3 → ℝ) 3 = 2 := by
    rw [clippedAbsSum_def, Fin.sum_univ_three]
    norm_num
  have hlam : waterfillThreshold (![4, 2, 1] : Fin 3 → ℝ) 2 = 3 :=
    (eq_waterfillThreshold_of_clippedAbsSum_eq (![4, 2, 1] : Fin 3 → ℝ) (by norm_num) hK1
      (by norm_num) hclip).symm
  have hprob : optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2 = ![1, 2 / 3, 1 / 3] := by
    ext i
    rw [optimalSparsifyProb_apply_of_lt_card (![4, 2, 1] : Fin 3 → ℝ) hK1 i, hlam]
    fin_cases i <;> norm_num
  have hvar : sparsifyVarianceObj (![4, 2, 1] : Fin 3 → ℝ)
      (optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2) = 4 := by
    rw [hprob, sparsifyVarianceObj_def, finThree_witness_supp, Fin.sum_univ_three]
    norm_num
  exact ⟨hlam, hprob, hvar⟩

/-- Concrete `Fin 3` positive witness for water-filling optimal stochastic sparsification:
for `g = ![4, 2, 1]` and budget `K = 2`, the water-filling threshold is `3`, the optimal
probabilities are `![1, 2 / 3, 1 / 3]`, the minimum excess variance is `4`, and every feasible
allocation incurs variance at least `4` (strictly improving upon uniform sampling `2 / 3`). -/
theorem exists_finThree_optimalSparsifyProb_witness :
    ∃ (g : Fin 3 → ℝ) (K : ℝ),
      waterfillThreshold g K = 3 ∧
      optimalSparsifyProb g K = ![1, 2 / 3, 1 / 3] ∧
      sparsifyVarianceObj g (optimalSparsifyProb g K) = 4 ∧
      sparsifyVarianceObj g (optimalSparsifyProb g K) <
        sparsifyVarianceObj g (fun _ ↦ 2 / 3) ∧
      ∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
        (∀ i, g i ≠ 0 → 0 < p i) → ∑ i, p i ≤ K →
        4 ≤ sparsifyVarianceObj g p := by
  obtain ⟨hlam, hprob, hvar⟩ := finThree_witness_var
  have hunif : sparsifyVarianceObj (![4, 2, 1] : Fin 3 → ℝ) (fun _ ↦ 2 / 3) = 21 / 2 := by
    rw [sparsifyVarianceObj_def, finThree_witness_supp, Fin.sum_univ_three]
    norm_num
  refine ⟨![4, 2, 1], 2, hlam, hprob, hvar, by linarith, fun p hp0 hp1 hp_pos hp_sum ↦ ?_⟩
  calc (4 : ℝ)
      = sparsifyVarianceObj (![4, 2, 1] : Fin 3 → ℝ)
          (optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2) := hvar.symm
    _ ≤ sparsifyVarianceObj (![4, 2, 1] : Fin 3 → ℝ) p :=
        sparsifyVarianceObj_optimalSparsifyProb_le (![4, 2, 1] : Fin 3 → ℝ) 2
          hp0 hp1 hp_pos hp_sum

/-- Concrete `Fin 3` separation witness showing that in the clipped water-filling regime, the
exact optimal variance is strictly greater than the unclipped Cauchy–Schwarz lower bound. -/
theorem exists_finThree_clipped_strictly_gt_unclipped :
    ∃ (g : Fin 3 → ℝ) (K : ℝ),
      g ≠ 0 ∧ 0 < K ∧
      K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) ∧
      (sparsifyShapeFactor g / (K / 3) - 1) * ∑ i, g i ^ 2 <
        sparsifyVarianceObj g (optimalSparsifyProb g K) := by
  obtain ⟨-, -, hvar⟩ := finThree_witness_var
  have hg : (![4, 2, 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 : (![4, 2, 1] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
    norm_num at h0
  have hK1 : (2 : ℝ) <
      ((Finset.univ.filter (fun i : Fin 3 ↦ (![4, 2, 1] : Fin 3 → ℝ) i ≠ 0)).card : ℝ) := by
    rw [finThree_witness_supp, Finset.card_fin]
    norm_num
  have hshape : sparsifyShapeFactor (![4, 2, 1] : Fin 3 → ℝ) = 7 / 9 := by
    rw [sparsifyShapeFactor_def, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hsum_sq : ∑ i : Fin 3, (![4, 2, 1] : Fin 3 → ℝ) i ^ 2 = 21 := by
    rw [Fin.sum_univ_three]
    norm_num
  refine ⟨![4, 2, 1], 2, hg, by norm_num, hK1, ?_⟩
  rw [hshape, hsum_sq, hvar]
  norm_num

end FinThreeWitnesses

end Optimization
