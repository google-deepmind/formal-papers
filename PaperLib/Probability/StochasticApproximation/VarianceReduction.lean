module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.Holder

/-!
# SPIDER Recursive Variance Reduction and Uniform Mini-Batch Sampling

This module formalizes finite-population uniform mini-batch sampling without replacement in real
inner product spaces and the abstract SPIDER (Stochastic Path-Integrated Differential Estimator)
recursive error process on filtered measure spaces:

1. **Finite-population uniform mini-batch sampling**
   (`ProbabilityTheory.miniBatchAvg`, `ProbabilityTheory.miniBatchAvg_def`,
   `ProbabilityTheory.miniBatchAvg_powersetCard_eq`,
   `ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq`,
   `ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le`,
   `ProbabilityTheory.sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`,
   `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`,
   `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le`,
   `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_norm_le`,
   `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_lipschitz`):
   exact combinatorial unbiasedness over uniform $b$-element subsets `S.powersetCard b`
   ($1 \le b \le |S|$), exact without-replacement variance identity with the finite-population
   correction factor $\frac{|S| - b}{(|S| - 1) b}$ (for $|S| \ge 2$), the universal upper bound
   $\frac{1}{b |S|} \sum_{r \in S} \|v_r - \bar{v}_S\|^2$ valid for all $1 \le b \le |S|$
   (including $|S| = 1$), the uniform norm bound $M^2 / b$, and the Lipschitz-difference
   specialization $(L^2 / b) \|x - y\|^2$.
2. **SPIDER periodic refresh index and telescoping window representation**
   (`ProbabilityTheory.spiderRefreshIndex`, `ProbabilityTheory.spiderRefreshIndex_def`,
   `ProbabilityTheory.spiderRefreshIndex_le`, `ProbabilityTheory.spiderRefreshIndex_mod_eq_zero`,
   `ProbabilityTheory.sub_spiderRefreshIndex_lt`, `ProbabilityTheory.spiderRefreshIndex_of_dvd`,
   `ProbabilityTheory.spiderRefreshIndex_succ_of_not_dvd`,
   `ProbabilityTheory.spider_error_eq_sum_Ioc`, `ProbabilityTheory.spider_error_ae_eq_sum_Ioc`):
   last refresh anchor $s_q(k) = k - (k \bmod q)$ and exact pathwise and almost-everywhere
   telescoping of a periodically reset recursive error sequence over $(s_q(k), k]$.
3. **Conditional one-step recursion, window second-moment bounds, and almost-sure consistency**
   (`ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero`,
   `ProbabilityTheory.condExp_norm_add_sq_ae_le_of_condExp_zero`,
   `ProbabilityTheory.integral_norm_sum_Ioc_sq_eq`,
   `ProbabilityTheory.spider_integral_norm_sq_eq`,
   `ProbabilityTheory.summable_sum_Ioc_spiderRefreshIndex`,
   `ProbabilityTheory.tsum_sum_Ioc_spiderRefreshIndex_le`,
   `ProbabilityTheory.spider_summable_integral_norm_sq`,
   `ProbabilityTheory.spider_ae_summable_norm_sq`,
   `ProbabilityTheory.spider_ae_tendsto_norm_zero`,
   `ProbabilityTheory.spider_ae_tendsto_norm_zero_of_step_bound`):
   conditional Pythagorean recursion for a single centered $L^2$ increment, exact second-moment
   expansion across a SPIDER refresh window, deterministic double-counting bound
   $\sum_{k=0}^\infty \sum_{j = s_q(k) + 1}^k a_j \le q \sum_{j=0}^\infty a_j$, and almost-sure
   square-summability and consistency $\|e_k\| \to 0$ a.e. under summable incremental variances.
4. **Nontrivial witnesses**
   (`ProbabilityTheory.exists_nontrivial_miniBatchAvg_strict_fpc`,
   `ProbabilityTheory.exists_nontrivial_spider_refresh_window`):
   a concrete finite-population mini-batch witness on `Fin 3` with $b = 2$ exhibiting strict
   finite-population variance reduction ($< 1 / b$) and a concrete $q = 2$ SPIDER refresh-window
   witness on the fair-coin probability space over `Bool`.

## Main declarations

* `ProbabilityTheory.miniBatchAvg`, `ProbabilityTheory.miniBatchAvg_def`,
  `ProbabilityTheory.miniBatchAvg_empty`, `ProbabilityTheory.miniBatchAvg_singleton`,
  `ProbabilityTheory.miniBatchAvg_const`, `ProbabilityTheory.miniBatchAvg_add`,
  `ProbabilityTheory.miniBatchAvg_sub`, `ProbabilityTheory.miniBatchAvg_smul`.
* `ProbabilityTheory.miniBatchAvg_powersetCard_eq`,
  `ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq`,
  `ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le`,
  `ProbabilityTheory.sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`,
  `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`,
  `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le`,
  `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_norm_le`,
  `ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_lipschitz`.
* `ProbabilityTheory.spiderRefreshIndex`, `ProbabilityTheory.spiderRefreshIndex_def`,
  `ProbabilityTheory.spiderRefreshIndex_zero`, `ProbabilityTheory.spiderRefreshIndex_le`,
  `ProbabilityTheory.spiderRefreshIndex_mod_eq_zero`,
  `ProbabilityTheory.sub_spiderRefreshIndex_lt`, `ProbabilityTheory.spiderRefreshIndex_of_dvd`,
  `ProbabilityTheory.spiderRefreshIndex_succ_of_not_dvd`,
  `ProbabilityTheory.spider_error_eq_sum_Ioc`, `ProbabilityTheory.spider_error_ae_eq_sum_Ioc`.
* `ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero`,
  `ProbabilityTheory.condExp_norm_add_sq_ae_le_of_condExp_zero`,
  `ProbabilityTheory.integral_norm_sum_Ioc_sq_eq`,
  `ProbabilityTheory.spider_integral_norm_sq_eq`,
  `ProbabilityTheory.summable_sum_Ioc_spiderRefreshIndex`,
  `ProbabilityTheory.tsum_sum_Ioc_spiderRefreshIndex_le`,
  `ProbabilityTheory.spider_summable_integral_norm_sq`,
  `ProbabilityTheory.spider_ae_summable_norm_sq`,
  `ProbabilityTheory.spider_ae_tendsto_norm_zero`,
  `ProbabilityTheory.spider_ae_tendsto_norm_zero_of_step_bound`.
* `ProbabilityTheory.exists_nontrivial_miniBatchAvg_strict_fpc`,
  `ProbabilityTheory.exists_nontrivial_spider_refresh_window`.

## References

* Camille Castera, Jérôme Bolte, Cédric Févotte, Edouard Pauwels, *Second-order step-size tuning
  of SGD for non-convex optimization*, arXiv:2103.03570 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Finite-population uniform mini-batch sampling -/

section MiniBatchDefs

variable {α E : Type*}

/-- The empirical average of a vector family `v : α → E` over a finite mini-batch `B : Finset α`:
`(#B : ℝ)⁻¹ • ∑ r ∈ B, v r` (evaluating to `0` on `∅`). -/
noncomputable def miniBatchAvg [AddCommMonoid E] [Module ℝ E] (v : α → E) (B : Finset α) : E :=
  (#B : ℝ)⁻¹ • ∑ r ∈ B, v r

/-- Definitional expansion of `ProbabilityTheory.miniBatchAvg`. -/
theorem miniBatchAvg_def [AddCommMonoid E] [Module ℝ E] (v : α → E) (B : Finset α) :
    miniBatchAvg v B = (#B : ℝ)⁻¹ • ∑ r ∈ B, v r := by
  rfl

/-- Over the empty mini-batch `∅`, `ProbabilityTheory.miniBatchAvg` equals `0`. -/
@[simp, grind =]
theorem miniBatchAvg_empty [AddCommMonoid E] [Module ℝ E] (v : α → E) :
    miniBatchAvg v (∅ : Finset α) = 0 := by
  simp [miniBatchAvg_def]

/-- Over a singleton mini-batch `{r}`, `ProbabilityTheory.miniBatchAvg` equals `v r`. -/
@[simp, grind =]
theorem miniBatchAvg_singleton [AddCommMonoid E] [Module ℝ E] (v : α → E) (r : α) :
    miniBatchAvg v ({r} : Finset α) = v r := by
  simp [miniBatchAvg_def]

/-- Over any nonempty mini-batch `B`, `ProbabilityTheory.miniBatchAvg` preserves constant
vectors. -/
theorem miniBatchAvg_const [AddCommMonoid E] [Module ℝ E] {B : Finset α} (hB : B.Nonempty) (c : E) :
    miniBatchAvg (fun _ ↦ c) B = c := by
  have hcard : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_ne_zero
  rw [miniBatchAvg_def, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard,
    one_smul]

/-- Additivity of `ProbabilityTheory.miniBatchAvg` in the vector family. -/
@[simp]
theorem miniBatchAvg_add [AddCommMonoid E] [Module ℝ E] (v w : α → E) (B : Finset α) :
    miniBatchAvg (fun r ↦ v r + w r) B = miniBatchAvg v B + miniBatchAvg w B := by
  simp only [miniBatchAvg_def, sum_add_distrib, smul_add]

/-- Subtractivity of `ProbabilityTheory.miniBatchAvg` in the vector family. -/
@[simp]
theorem miniBatchAvg_sub [AddCommGroup E] [Module ℝ E] (v w : α → E) (B : Finset α) :
    miniBatchAvg (fun r ↦ v r - w r) B = miniBatchAvg v B - miniBatchAvg w B := by
  simp only [miniBatchAvg_def, sum_sub_distrib, smul_sub]

/-- Real scalar homogeneity of `ProbabilityTheory.miniBatchAvg`. -/
@[simp]
theorem miniBatchAvg_smul [AddCommMonoid E] [Module ℝ E] (c : ℝ) (v : α → E) (B : Finset α) :
    miniBatchAvg (fun r ↦ c • v r) B = c • miniBatchAvg v B := by
  rw [miniBatchAvg_def, miniBatchAvg_def, ← smul_sum, smul_comm]

end MiniBatchDefs

section MiniBatchSampling

variable {α E : Type*}

private lemma card_filter_mem_powersetCard_aux [DecidableEq α] {S : Finset α} {r : α} (hr : r ∈ S)
    {b : ℕ} (hb : 1 ≤ b) :
    #((S.powersetCard b).filter (r ∈ ·)) = Nat.choose (#S - 1) (b - 1) := by
  have hfilt : (S.powersetCard b).filter (r ∈ ·) = (S.powersetCard b).filter ({r} ⊆ ·) := by
    ext B; simp [Finset.singleton_subset_iff]
  rw [hfilt, card_filter_powersetCard_subset {r} S b (Finset.singleton_subset_iff.mpr hr)
    (by simpa), Finset.card_singleton]

private lemma card_filter_pair_mem_powersetCard_aux [DecidableEq α] {S : Finset α} {r₁ r₂ : α}
    (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) (hne : r₁ ≠ r₂) {b : ℕ} (hb : 2 ≤ b) :
    #((S.powersetCard b).filter (fun B ↦ r₁ ∈ B ∧ r₂ ∈ B)) = Nat.choose (#S - 2) (b - 2) := by
  have hfilt : (S.powersetCard b).filter (fun B ↦ r₁ ∈ B ∧ r₂ ∈ B) =
      (S.powersetCard b).filter ({r₁, r₂} ⊆ ·) := by
    ext B; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hsub : ({r₁, r₂} : Finset α) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hr₁, Finset.singleton_subset_iff.mpr hr₂⟩
  have hcard : #({r₁, r₂} : Finset α) = 2 := card_pair hne
  rw [hfilt, card_filter_powersetCard_subset {r₁, r₂} S b hsub (by omega), hcard]

private lemma sum_powersetCard_sum_vec [AddCommMonoid E] [Module ℝ E] (S : Finset α) {b : ℕ}
    (hb : 1 ≤ b) (v : α → E) :
    ∑ B ∈ S.powersetCard b, ∑ r ∈ B, v r = (Nat.choose (#S - 1) (b - 1) : ℝ) • ∑ r ∈ S, v r := by
  classical
  have hsub : ∀ B ∈ S.powersetCard b, ∑ r ∈ B, v r = ∑ r ∈ S, if r ∈ B then v r else 0 :=
    fun B hB ↦ by
      rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr (mem_powersetCard.mp hB).1]
  rw [sum_congr rfl hsub, sum_comm, smul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [← sum_filter, sum_const, card_filter_mem_powersetCard_aux hr hb, Nat.cast_smul_eq_nsmul]

/-- **Unbiasedness of uniform without-replacement mini-batch sampling**: for any finite population
`S : Finset α`, vector family `v : α → E` in a real vector space `E`, and batch size `1 ≤ b ≤ #S`,
averaging `miniBatchAvg v B` uniformly over `S.powersetCard b` recovers the population average
`miniBatchAvg v S`. -/
theorem miniBatchAvg_powersetCard_eq [AddCommMonoid E] [Module ℝ E] {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    (Nat.choose #S b : ℝ)⁻¹ • ∑ B ∈ S.powersetCard b, miniBatchAvg v B = miniBatchAvg v S := by
  have hS1 : 1 ≤ #S := hb1.trans hbS
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose #S b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbS).ne'
  have hcard : ∀ B ∈ S.powersetCard b, miniBatchAvg v B = (b : ℝ)⁻¹ • ∑ r ∈ B, v r := fun B hB ↦ by
    rw [miniBatchAvg_def, (mem_powersetCard.mp hB).2]
  have hchoose : #S * Nat.choose (#S - 1) (b - 1) = b * Nat.choose #S b := by
    have h := Nat.add_one_mul_choose_eq (#S - 1) (b - 1)
    rw [Nat.sub_add_cancel hS1, Nat.sub_add_cancel hb1] at h
    linarith
  have hchooseR : (#S : ℝ) * (Nat.choose (#S - 1) (b - 1) : ℝ) =
      (b : ℝ) * (Nat.choose #S b : ℝ) := by exact_mod_cast hchoose
  rw [sum_congr rfl hcard, ← smul_sum, sum_powersetCard_sum_vec S hb1 v, smul_smul, smul_smul,
    miniBatchAvg_def]
  congr 1
  field_simp [hb_ne, hS_ne, hch_ne]
  linarith

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pythagorean variance decomposition on a finite set**: for any `S : Finset α` and `v : α → E`
in a real inner product space,
`∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 = (∑ r ∈ S, ‖v r‖ ^ 2) - (#S : ℝ) * ‖miniBatchAvg v S‖ ^ 2`.
-/
theorem sum_norm_sub_miniBatchAvg_sq_eq (S : Finset α) (v : α → E) :
    ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 =
      (∑ r ∈ S, ‖v r‖ ^ 2) - (#S : ℝ) * ‖miniBatchAvg v S‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
    have hsum_v : ∑ r ∈ S, v r = (#S : ℝ) • miniBatchAvg v S := by
      rw [miniBatchAvg_def, smul_smul, mul_inv_cancel₀ hcard, one_smul]
    calc ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2
        = ∑ r ∈ S, (‖v r‖ ^ 2 - 2 * ⟪v r, miniBatchAvg v S⟫_ℝ + ‖miniBatchAvg v S‖ ^ 2) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [norm_sub_sq_real]
      _ = (∑ r ∈ S, ‖v r‖ ^ 2) - 2 * ⟪∑ r ∈ S, v r, miniBatchAvg v S⟫_ℝ +
            (#S : ℝ) * ‖miniBatchAvg v S‖ ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, sum_const, nsmul_eq_mul]
      _ = (∑ r ∈ S, ‖v r‖ ^ 2) - (#S : ℝ) * ‖miniBatchAvg v S‖ ^ 2 := by
          rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

/-- Centered sum-of-squares upper bound on a finite set:
`∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 ≤ ∑ r ∈ S, ‖v r‖ ^ 2`. -/
theorem sum_norm_sub_miniBatchAvg_sq_le (S : Finset α) (v : α → E) :
    ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 ≤ ∑ r ∈ S, ‖v r‖ ^ 2 := by
  rw [sum_norm_sub_miniBatchAvg_sq_eq]
  have hnonneg : 0 ≤ (#S : ℝ) * ‖miniBatchAvg v S‖ ^ 2 := by positivity
  linarith

private lemma norm_sum_sq_eq_diag_add_offdiag [DecidableEq α] (B : Finset α) (u : α → E) :
    ‖∑ r ∈ B, u r‖ ^ 2 =
      (∑ r ∈ B, ‖u r‖ ^ 2) + ∑ r₁ ∈ B, ∑ r₂ ∈ B, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hsplit : ∀ r₁ ∈ B,
      ⟪u r₁, ∑ r₂ ∈ B, u r₂⟫_ℝ =
        ‖u r₁‖ ^ 2 + ∑ r₂ ∈ B, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0 := fun r₁ hr₁ ↦ by
    rw [inner_sum, ← add_sum_erase _ _ hr₁, real_inner_self_eq_norm_sq]
    congr 1
    rw [← add_sum_erase _ _ hr₁]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    refine sum_congr rfl fun r₂ hr₂ ↦ ?_
    simp [(mem_erase.mp hr₂).1.symm]
  rw [sum_congr rfl hsplit, sum_add_distrib]

private lemma sum_powersetCard_norm_sum_sq_eq_zero_mean {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hS2 : 2 ≤ #S) (u : α → E) (hzero : ∑ r ∈ S, u r = 0) :
    ∑ B ∈ S.powersetCard b, ‖∑ r ∈ B, u r‖ ^ 2 =
      (Nat.choose (#S - 2) (b - 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
  classical
  have hdiag : ∑ B ∈ S.powersetCard b, ∑ r ∈ B, ‖u r‖ ^ 2 =
      (Nat.choose (#S - 1) (b - 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
    simpa only [smul_eq_mul] using sum_powersetCard_sum_vec S hb1 (fun r ↦ ‖u r‖ ^ 2)
  have hoff_S : ∑ r₁ ∈ S, ∑ r₂ ∈ S, (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) =
      -∑ r ∈ S, ‖u r‖ ^ 2 := by
    have h0 : ‖∑ r ∈ S, u r‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow (by norm_num)]
    rw [norm_sum_sq_eq_diag_add_offdiag S u] at h0
    linarith
  have hsum_split : ∑ B ∈ S.powersetCard b, ‖∑ r ∈ B, u r‖ ^ 2 =
      (∑ B ∈ S.powersetCard b, ∑ r ∈ B, ‖u r‖ ^ 2) +
        ∑ B ∈ S.powersetCard b,
          ∑ r₁ ∈ B, ∑ r₂ ∈ B, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun B _ ↦ norm_sum_sq_eq_diag_add_offdiag B u
  rcases lt_or_ge b 2 with hb_lt | hb2
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    have hoff_zero : ∑ B ∈ S.powersetCard 1,
        ∑ r₁ ∈ B, ∑ r₂ ∈ B, (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) = 0 := by
      refine sum_eq_zero fun B hB ↦ ?_
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hB).2
      simp
    rw [hsum_split, hdiag, hoff_zero, add_zero]
    simp
  · have hoff_B : ∑ B ∈ S.powersetCard b,
        ∑ r₁ ∈ B, ∑ r₂ ∈ B, (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) =
        (Nat.choose (#S - 2) (b - 2) : ℝ) *
          ∑ r₁ ∈ S, ∑ r₂ ∈ S, (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) := by
      have hpad : ∀ B ∈ S.powersetCard b,
          (∑ r₁ ∈ B, ∑ r₂ ∈ B, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) =
            ∑ r₁ ∈ S, ∑ r₂ ∈ S,
              if r₁ ∈ B ∧ r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0 := by
        intro B hB
        have hBS : B ⊆ S := (mem_powersetCard.mp hB).1
        have hinner : ∀ r₁ ∈ B,
            (∑ r₂ ∈ B, if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) =
              ∑ r₂ ∈ S, if r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0 := by
          intro r₁ _
          have h1 : B = S.filter (· ∈ B) := by
            rw [filter_mem_eq_inter, Finset.inter_eq_right.mpr hBS]
          conv_lhs => rw [h1]
          rw [sum_filter]
        rw [sum_congr rfl hinner]
        have h1 : B = S.filter (· ∈ B) := by
          rw [filter_mem_eq_inter, Finset.inter_eq_right.mpr hBS]
        calc (∑ r₁ ∈ B, ∑ r₂ ∈ S,
                if r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0)
            = ∑ r₁ ∈ S.filter (· ∈ B), ∑ r₂ ∈ S,
                if r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0 := by rw [← h1]
          _ = ∑ r₁ ∈ S, if r₁ ∈ B then
                (∑ r₂ ∈ S, if r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0)
              else 0 := by rw [sum_filter]
          _ = ∑ r₁ ∈ S, ∑ r₂ ∈ S,
              if r₁ ∈ B ∧ r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0 := by
            refine sum_congr rfl fun r₁ _ ↦ ?_
            by_cases hr₁ : r₁ ∈ B
            · simp only [hr₁, ↓reduceIte, true_and]
            · simp only [hr₁, ↓reduceIte, false_and, sum_const_zero]
      rw [sum_congr rfl hpad, sum_comm]
      have hswap : ∀ r₁ ∈ S,
          (∑ B ∈ S.powersetCard b, ∑ r₂ ∈ S,
              if r₁ ∈ B ∧ r₂ ∈ B then (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) else 0) =
            ∑ r₂ ∈ S, (Nat.choose (#S - 2) (b - 2) : ℝ) *
              (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) := by
        intro r₁ hr₁
        rw [sum_comm]
        refine sum_congr rfl fun r₂ hr₂ ↦ ?_
        by_cases hne : r₁ ≠ r₂
        · have hne_ite : (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) = ⟪u r₁, u r₂⟫_ℝ :=
            ite_eq_left_iff.mpr fun h ↦ (h hne).elim
          simp only [hne_ite]
          rw [← sum_filter, sum_const,
            card_filter_pair_mem_powersetCard_aux hr₁ hr₂ hne hb2, nsmul_eq_mul]
        · have hz : (if r₁ ≠ r₂ then ⟪u r₁, u r₂⟫_ℝ else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ (hne h).elim
          simp only [hz, ite_self, sum_const_zero, mul_zero]
      rw [sum_congr rfl hswap, mul_sum]
      refine sum_congr rfl fun r₁ _ ↦ ?_
      rw [mul_sum]
    have hpascal : Nat.choose (#S - 1) (b - 1) =
        Nat.choose (#S - 2) (b - 2) + Nat.choose (#S - 2) (b - 1) := by
      have h1 : #S - 1 = (#S - 2) + 1 := by omega
      have h2 : b - 1 = (b - 2) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
    have hpascalR : (Nat.choose (#S - 1) (b - 1) : ℝ) - (Nat.choose (#S - 2) (b - 2) : ℝ) =
        (Nat.choose (#S - 2) (b - 1) : ℝ) := by
      have : (Nat.choose (#S - 1) (b - 1) : ℝ) =
          (Nat.choose (#S - 2) (b - 2) : ℝ) + (Nat.choose (#S - 2) (b - 1) : ℝ) := by
        exact_mod_cast hpascal
      linarith
    rw [hsum_split, hdiag, hoff_B, hoff_S]
    calc (Nat.choose (#S - 1) (b - 1) : ℝ) * (∑ r ∈ S, ‖u r‖ ^ 2) +
          (Nat.choose (#S - 2) (b - 2) : ℝ) * -∑ r ∈ S, ‖u r‖ ^ 2
        = ((Nat.choose (#S - 1) (b - 1) : ℝ) - (Nat.choose (#S - 2) (b - 2) : ℝ)) *
            ∑ r ∈ S, ‖u r‖ ^ 2 := by ring
      _ = (Nat.choose (#S - 2) (b - 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := by rw [hpascalR]

private lemma choose_fpc_identity {N b : ℕ} (hb1 : 1 ≤ b) (hbN : b ≤ N) (hN2 : 2 ≤ N) :
    N * (N - 1) * Nat.choose (N - 2) (b - 1) = b * (N - b) * Nat.choose N b := by
  have h1 : N * Nat.choose (N - 1) (b - 1) = b * Nat.choose N b := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (b - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hb1] at h
    linarith
  rcases eq_or_lt_of_le hbN with rfl | hlt
  · have hzero : Nat.choose (b - 2) (b - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.sub_self]
    simp
  · have h2 : (N - 1) * Nat.choose (N - 2) (b - 1) = (N - b) * Nat.choose (N - 1) (b - 1) := by
      have hsym1 : Nat.choose (N - 2) (b - 1) = Nat.choose (N - 2) (N - b - 1) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      have hsym2 : Nat.choose (N - 1) (b - 1) = Nat.choose (N - 1) (N - b) := by
        rw [← Nat.choose_symm (by omega)]
        congr 1; omega
      rw [hsym1, hsym2]
      have h := Nat.add_one_mul_choose_eq (N - 2) (N - b - 1)
      have hsub1 : N - 2 + 1 = N - 1 := by omega
      have hsub2 : N - b - 1 + 1 = N - b := by omega
      rw [hsub1, hsub2] at h
      linarith
    calc N * (N - 1) * Nat.choose (N - 2) (b - 1)
        = N * ((N - 1) * Nat.choose (N - 2) (b - 1)) := by ring
      _ = N * ((N - b) * Nat.choose (N - 1) (b - 1)) := by rw [h2]
      _ = (N - b) * (N * Nat.choose (N - 1) (b - 1)) := by ring
      _ = (N - b) * (b * Nat.choose N b) := by rw [h1]
      _ = b * (N - b) * Nat.choose N b := by ring

/-- Exact unnormalized sum of squared mini-batch deviations over `S.powersetCard b` for `1 ≤ b`
and `2 ≤ #S`. -/
theorem sum_powersetCard_norm_miniBatchAvg_sub_sq_eq {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hS2 : 2 ≤ #S) (v : α → E) :
    ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 =
      ((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S - 2) (b - 1) : ℝ)) *
        ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 := by
  let u : α → E := fun r ↦ v r - miniBatchAvg v S
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : ∑ r ∈ S, u r = 0 := by
    simp only [u, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, miniBatchAvg_def,
      smul_smul, mul_inv_cancel₀ hS_ne, one_smul, sub_self]
  have hrewrite : ∀ B ∈ S.powersetCard b,
      ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 = (b : ℝ)⁻¹ ^ 2 * ‖∑ r ∈ B, u r‖ ^ 2 := by
    intro B hB
    have hcard : #B = b := (mem_powersetCard.mp hB).2
    have hBne : B.Nonempty := card_pos.mp (by omega)
    have hdiff : miniBatchAvg v B - miniBatchAvg v S = (b : ℝ)⁻¹ • ∑ r ∈ B, u r := by
      rw [← miniBatchAvg_const hBne (miniBatchAvg v S), ← miniBatchAvg_sub, miniBatchAvg_def, hcard]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [sum_congr rfl hrewrite, ← mul_sum,
    sum_powersetCard_norm_sum_sq_eq_zero_mean hb1 hS2 u hzero, mul_assoc]

/-- **Exact without-replacement mini-batch variance identity**: for any finite population `S` with
`2 ≤ #S`, batch size `1 ≤ b ≤ #S`, and vectors `v : α → E` in a real inner product space,
averaging `‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2` uniformly over `S.powersetCard b` equals
the finite-population-corrected variance
`((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)`. -/
theorem inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (hS2 : 2 ≤ #S) (v : α → E) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 =
      ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) *
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1_ne : (#S - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS2
    linarith
  have hch_ne : (Nat.choose #S b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbS).ne'
  have hidR : (#S : ℝ) * (#S - 1 : ℝ) * (Nat.choose (#S - 2) (b - 1) : ℝ) =
      (b : ℝ) * (#S - b : ℝ) * (Nat.choose #S b : ℝ) := by
    have hid := choose_fpc_identity hb1 hbS hS2
    have hcast : ((#S * (#S - 1) * Nat.choose (#S - 2) (b - 1) : ℕ) : ℝ) =
        ((b * (#S - b) * Nat.choose #S b : ℕ) : ℝ) := by exact_mod_cast hid
    push_cast [Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_sub hbS] at hcast
    exact hcast
  rw [sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hS2 v]
  have hcoeff : (Nat.choose #S b : ℝ)⁻¹ * ((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S - 2) (b - 1) : ℝ)) =
      ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) * (#S : ℝ)⁻¹ := by
    field_simp [hb_ne, hS_ne, hS1_ne, hch_ne]
    linarith
  calc (Nat.choose #S b : ℝ)⁻¹ *
        (((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S - 2) (b - 1) : ℝ)) *
          ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)
      = ((Nat.choose #S b : ℝ)⁻¹ * ((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S - 2) (b - 1) : ℝ))) *
          ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 := by ring
    _ = (((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) * (#S : ℝ)⁻¹) *
          ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 := by rw [hcoeff]
    _ = ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) *
          ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by ring

/-- **Universal without-replacement mini-batch variance upper bound**: for every finite population
`S : Finset α`, batch size `1 ≤ b ≤ #S` (including `#S = 1`), and vector family `v : α → E` in a
real inner product space, the uniform without-replacement mini-batch variance is at most
`((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ)`. -/
theorem inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 ≤
      ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) := by
  rcases lt_or_ge #S 2 with hS_lt | hS2
  · have hSeq : #S = 1 := by omega
    have hbeq : b = #S := by omega
    rw [hbeq, powersetCard_self]
    simp only [Nat.choose_self, Nat.cast_one, inv_one, sum_singleton, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Nat.cast_nonneg _)
  · rw [inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hbS hS2 v]
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS1_pos : (0 : ℝ) < (#S - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS2
      linarith
    have hfpc : (#S - b : ℝ) / ((#S - 1 : ℝ) * b) ≤ (b : ℝ)⁻¹ := by
      have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      rw [div_le_iff₀ (mul_pos hS1_pos hb_pos)]
      rw [inv_mul_eq_div, mul_div_cancel_right₀ _ hb_pos.ne']
      linarith
    have hvar_nonneg : 0 ≤ (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 := by
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) *
          ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)
        ≤ (b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfpc hvar_nonneg
      _ = ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) := by
          rw [div_eq_inv_mul]

/-- **Uniform norm-bounded mini-batch variance bound**: if `∀ r ∈ S, ‖v r‖ ≤ M` with `0 ≤ M`, then
for every batch size `1 ≤ b ≤ #S`, the uniform without-replacement mini-batch variance is at most
`M ^ 2 / (b : ℝ)`. -/
theorem inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_norm_le {S : Finset α}
    {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) {v : α → E} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ r ∈ S, ‖v r‖ ≤ M) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 ≤
      M ^ 2 / (b : ℝ) := by
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_le : ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 ≤ (#S : ℝ) * M ^ 2 := by
    calc ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2
        ≤ ∑ r ∈ S, ‖v r‖ ^ 2 := sum_norm_sub_miniBatchAvg_sq_le S v
      _ ≤ ∑ _r ∈ S, M ^ 2 := sum_le_sum fun r hr ↦ by
          nlinarith [hv r hr, norm_nonneg (v r)]
      _ = (#S : ℝ) * M ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have havg_le : (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 ≤ M ^ 2 := by
    calc (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2
        ≤ (#S : ℝ)⁻¹ * ((#S : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]
  calc (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
      ≤ ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) :=
        inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le hb1 hbS v
    _ ≤ M ^ 2 / (b : ℝ) := div_le_div_of_nonneg_right havg_le (Nat.cast_nonneg b)

/-- **Lipschitz-difference mini-batch variance bound**: for a family of component operators
`g : α → X → E` satisfying `‖g r x - g r y‖ ≤ L * ‖x - y‖` for all `r ∈ S` (with `0 ≤ L`), the
uniform without-replacement mini-batch variance of `r ↦ g r x - g r y` over `S.powersetCard b`
(`1 ≤ b ≤ #S`) is at most `(L ^ 2 / (b : ℝ)) * ‖x - y‖ ^ 2`. -/
theorem inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_lipschitz
    {X : Type*} [SeminormedAddCommGroup X] {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S)
    {g : α → X → E} {L : ℝ} (hL : 0 ≤ L) (x y : X)
    (hg : ∀ r ∈ S, ‖g r x - g r y‖ ≤ L * ‖x - y‖) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b,
          ‖miniBatchAvg (fun r ↦ g r x - g r y) B -
            miniBatchAvg (fun r ↦ g r x - g r y) S‖ ^ 2 ≤
      (L ^ 2 / (b : ℝ)) * ‖x - y‖ ^ 2 := by
  have h := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_norm_le hb1 hbS
    (v := fun r ↦ g r x - g r y) (M := L * ‖x - y‖) (mul_nonneg hL (norm_nonneg _)) hg
  calc (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b,
          ‖miniBatchAvg (fun r ↦ g r x - g r y) B -
            miniBatchAvg (fun r ↦ g r x - g r y) S‖ ^ 2
      ≤ (L * ‖x - y‖) ^ 2 / (b : ℝ) := h
    _ = (L ^ 2 / (b : ℝ)) * ‖x - y‖ ^ 2 := by ring

end MiniBatchSampling

/-! ### SPIDER refresh index and telescoping window representation -/

section SpiderRefreshIndex

/-- The last periodic refresh index `s_q(k) = k - k % q` at or before step `k` for refresh period
`q : ℕ`. -/
def spiderRefreshIndex (q k : ℕ) : ℕ :=
  k - k % q

/-- Definitional expansion of `ProbabilityTheory.spiderRefreshIndex`. -/
theorem spiderRefreshIndex_def (q k : ℕ) : spiderRefreshIndex q k = k - k % q := by
  rfl

/-- At step `0`, the SPIDER refresh index is `0`. -/
@[simp, grind =]
theorem spiderRefreshIndex_zero (q : ℕ) : spiderRefreshIndex q 0 = 0 := by
  simp [spiderRefreshIndex_def]

/-- The SPIDER refresh index satisfies `spiderRefreshIndex q k ≤ k`. -/
theorem spiderRefreshIndex_le (q k : ℕ) : spiderRefreshIndex q k ≤ k :=
  Nat.sub_le k (k % q)

/-- Exact quotient-multiple representation `spiderRefreshIndex q k = q * (k / q)`. -/
theorem spiderRefreshIndex_eq_mul_div (q k : ℕ) : spiderRefreshIndex q k = q * (k / q) := by
  rw [spiderRefreshIndex_def]
  have h := Nat.div_add_mod k q
  omega

/-- The SPIDER refresh index is always divisible by the refresh period `q`. -/
theorem spiderRefreshIndex_mod_eq_zero (q k : ℕ) : spiderRefreshIndex q k % q = 0 := by
  rw [spiderRefreshIndex_eq_mul_div, Nat.mul_mod_right]

/-- For positive refresh period `0 < q`, the window length `k - spiderRefreshIndex q k` is
strictly less than `q`. -/
theorem sub_spiderRefreshIndex_lt {q : ℕ} (hq : 0 < q) (k : ℕ) :
    k - spiderRefreshIndex q k < q := by
  rw [spiderRefreshIndex_def]
  have hle : k % q ≤ k := Nat.mod_le k q
  have hlt : k % q < q := Nat.mod_lt k hq
  omega

/-- At any refresh step `k % q = 0`, `spiderRefreshIndex q k = k`. -/
theorem spiderRefreshIndex_of_dvd {q k : ℕ} (hk : k % q = 0) : spiderRefreshIndex q k = k := by
  rw [spiderRefreshIndex_def, hk, Nat.sub_zero]

/-- At any non-refresh step `(k + 1) % q ≠ 0`, the SPIDER refresh index does not advance:
`spiderRefreshIndex q (k + 1) = spiderRefreshIndex q k`. -/
theorem spiderRefreshIndex_succ_of_not_dvd {q k : ℕ} (hk : (k + 1) % q ≠ 0) :
    spiderRefreshIndex q (k + 1) = spiderRefreshIndex q k := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [spiderRefreshIndex_def]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    rw [spiderRefreshIndex_eq_mul_div, spiderRefreshIndex_eq_mul_div]
    have hdiv : (k + 1) / q = k / q := by
      have h1 := Nat.div_add_mod k q
      have h2 := Nat.div_add_mod (k + 1) q
      have hm1 := Nat.mod_lt k hq
      have hm2 := Nat.mod_lt (k + 1) hq
      have hpos : 0 < (k + 1) % q := Nat.pos_of_ne_zero hk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : q * ((k + 1) / q + 1) ≤ q * (k / q) := Nat.mul_le_mul_left q hlt
        have hexp : q * ((k + 1) / q + 1) = q * ((k + 1) / q) + q := by ring
        omega
      · have hmul : q * (k / q + 1) ≤ q * ((k + 1) / q) := Nat.mul_le_mul_left q hgt
        have hexp : q * (k / q + 1) = q * (k / q) + q := by ring
        omega
    rw [hdiv]

private lemma mod_ne_zero_of_mem_Ioc_spiderRefreshIndex {q k j : ℕ}
    (hj : j ∈ Finset.Ioc (spiderRefreshIndex q k) k) : j % q ≠ 0 := by
  rw [Finset.mem_Ioc] at hj
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [spiderRefreshIndex_def, Nat.mod_zero, Nat.sub_self] at hj
    simp only [Nat.mod_zero]
    omega
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have hs := spiderRefreshIndex_eq_mul_div q k
    have hlen := sub_spiderRefreshIndex_lt hq k
    have hle := spiderRefreshIndex_le q k
    intro hmod
    have hjdiv := Nat.div_add_mod j q
    rw [hmod, add_zero] at hjdiv
    have h1 : q * (k / q) < q * (j / q) := by omega
    have h2 : q * (j / q) < q * (k / q + 1) := by
      have : q * (k / q + 1) = q * (k / q) + q := by ring
      omega
    have hlt1 : k / q < j / q := lt_of_mul_lt_mul_left h1 (Nat.zero_le q)
    have hlt2 : j / q < k / q + 1 := lt_of_mul_lt_mul_left h2 (Nat.zero_le q)
    omega

/-- **Pathwise SPIDER telescoping window representation**: if `e, ξ : ℕ → E` satisfy the periodic
reset `e k = 0` whenever `k % q = 0` and the additive recursion `e (k + 1) = e k + ξ (k + 1)`
whenever `(k + 1) % q ≠ 0`, then `e k = ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ξ j` for
every `k : ℕ`. -/
theorem spider_error_eq_sum_Ioc {E : Type*} [AddCommMonoid E] {q : ℕ} {e ξ : ℕ → E}
    (hreset : ∀ k, k % q = 0 → e k = 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) = e k + ξ (k + 1)) (k : ℕ) :
    e k = ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ξ j := by
  induction k with
  | zero =>
    rw [hreset 0 (Nat.zero_mod q), spiderRefreshIndex_zero, Finset.Ioc_self, Finset.sum_empty]
  | succ m ih =>
    by_cases hmod : (m + 1) % q = 0
    · rw [hreset (m + 1) hmod, spiderRefreshIndex_of_dvd hmod, Finset.Ioc_self, Finset.sum_empty]
    · rw [hrec m hmod, ih, spiderRefreshIndex_succ_of_not_dvd hmod,
        Finset.sum_Ioc_succ_top (spiderRefreshIndex_le q m)]

/-- **Almost-everywhere SPIDER telescoping window representation**: if `e, ξ : ℕ → Ω → E` satisfy
`e k =ᵐ[μ] 0` whenever `k % q = 0` and `e (k + 1) =ᵐ[μ] e k + ξ (k + 1)` whenever
`(k + 1) % q ≠ 0`, then for every `k : ℕ`,
`e k =ᵐ[μ] fun ω ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ξ j ω`. -/
theorem spider_error_ae_eq_sum_Ioc {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [AddCommMonoid E] {q : ℕ} {e ξ : ℕ → Ω → E}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1)) (k : ℕ) :
    e k =ᵐ[μ] fun ω ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ξ j ω := by
  induction k with
  | zero =>
    filter_upwards [hreset 0 (Nat.zero_mod q)] with ω hω
    simpa [spiderRefreshIndex_zero] using hω
  | succ m ih =>
    by_cases hmod : (m + 1) % q = 0
    · filter_upwards [hreset (m + 1) hmod] with ω hω
      simpa [spiderRefreshIndex_of_dvd hmod] using hω
    · filter_upwards [hrec m hmod, ih] with ω hstep hm
      simp only [Pi.add_apply] at hstep
      rw [hstep, hm, spiderRefreshIndex_succ_of_not_dvd hmod,
        Finset.sum_Ioc_succ_top (spiderRefreshIndex_le q m)]

end SpiderRefreshIndex

/-! ### Conditional one-step recursion, window second-moment bounds, and SPIDER consistency -/

section ConditionalRecursionAndDoubleCounting

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Conditional one-step squared-norm recursion** for a single centered `L^2` Hilbert-space
increment: on a finite measure space, if `X` is strongly `ℱ k`-measurable in `L^2(μ; E)`,
`Y ∈ L^2(μ; E)` satisfies `μ[Y | ℱ k] =ᵐ[μ] 0`, and `Z =ᵐ[μ] X + Y`, then
`μ[(fun ω ↦ ‖Z ω‖ ^ 2) | ℱ k] =ᵐ[μ] (fun ω ↦ ‖X ω‖ ^ 2) + μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k]`. -/
theorem condExp_norm_add_sq_ae_eq_of_condExp_zero [IsFiniteMeasure μ]
    {X Y Z : Ω → E} {k : ℕ}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 μ)
    (hY_L2 : MemLp Y 2 μ) (hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0) (hZ : Z =ᵐ[μ] X + Y) :
    μ[(fun ω ↦ ‖Z ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (fun ω ↦ ‖X ω‖ ^ 2) + μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] := by
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX_L2.integrable_norm_pow (by norm_num)
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY_L2.integrable_norm_pow (by norm_num)
  have hY_int : Integrable Y μ := hY_L2.integrable one_le_two
  have hinner_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 hY_L2)
  have h2inner_int : Integrable (fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) μ := hinner_int.const_mul 2
  have hZ_sq : (fun ω ↦ ‖Z ω‖ ^ 2) =ᵐ[μ]
      ((fun ω ↦ ‖X ω‖ ^ 2) + fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) + fun ω ↦ ‖Y ω‖ ^ 2 := by
    filter_upwards [hZ] with ω hω
    simp only [Pi.add_apply] at hω ⊢
    rw [hω, norm_add_sq_real]
  have hcond_split : μ[(fun ω ↦ ‖Z ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      (μ[(fun ω ↦ ‖X ω‖ ^ 2) | ℱ k] + μ[(fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) | ℱ k]) +
        μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] :=
    (condExp_congr_ae hZ_sq).trans <|
      (condExp_add (hX_sq.add h2inner_int) hY_sq (ℱ k)).trans <|
        (condExp_add hX_sq h2inner_int (ℱ k)).add EventuallyEq.rfl
  have hcond_X : μ[(fun ω ↦ ‖X ω‖ ^ 2) | ℱ k] = fun ω ↦ ‖X ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hX_meas.norm.pow 2) hX_sq
  have hcond_inner : μ[(fun ω ↦ ⟪X ω, Y ω⟫_ℝ) | ℱ k] =ᵐ[μ] 0 := by
    have hpull : μ[(fun ω ↦ ⟪X ω, Y ω⟫_ℝ) | ℱ k] =ᵐ[μ] fun ω ↦ ⟪X ω, μ[Y | ℱ k] ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas hinner_int hY_int
    filter_upwards [hpull, hY_zero] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
  have hcond_cross : μ[(fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) | ℱ k] =ᵐ[μ] 0 := by
    rw [show (fun ω ↦ 2 * ⟪X ω, Y ω⟫_ℝ) = (2 : ℝ) • fun ω ↦ ⟪X ω, Y ω⟫_ℝ by
      ext ω; simp [smul_eq_mul]]
    filter_upwards [condExp_smul (2 : ℝ) (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) (ℱ k), hcond_inner] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, smul_zero]
  filter_upwards [hcond_split, hcond_cross] with ω hs hc
  rw [hcond_X] at hs
  simp only [Pi.add_apply, Pi.zero_apply] at hs hc ⊢
  linarith

/-- Conditional one-step squared-norm upper bound when the conditional variance of the centered
`L^2` increment `Y` is dominated by `C : Ω → ℝ`. -/
theorem condExp_norm_add_sq_ae_le_of_condExp_zero [IsFiniteMeasure μ]
    {X Y Z : Ω → E} {C : Ω → ℝ} {k : ℕ}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 μ)
    (hY_L2 : MemLp Y 2 μ) (hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0) (hZ : Z =ᵐ[μ] X + Y)
    (hC : μ[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] ≤ᵐ[μ] C) :
    μ[(fun ω ↦ ‖Z ω‖ ^ 2) | ℱ k] ≤ᵐ[μ] (fun ω ↦ ‖X ω‖ ^ 2) + C := by
  filter_upwards [condExp_norm_add_sq_ae_eq_of_condExp_zero hX_meas hX_L2 hY_L2 hY_zero hZ,
    hC] with ω heq hle
  simp only [Pi.add_apply] at heq ⊢
  linarith

private lemma sum_Ioc_eq_sum_Ico_succ {β : Type*} [AddCommMonoid β] (s k : ℕ) (f : ℕ → β) :
    ∑ j ∈ Finset.Ioc s k, f j = ∑ m ∈ Finset.Ico s k, f (m + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_Ioc] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ioc] at hj
    have : j - 1 + 1 = j := by omega
    rw [this]

/-- **Window second-moment Pythagorean identity** over `Finset.Ioc s k`: for `s ≤ k` and a sequence
`ξ : ℕ → Ω → E` whose positive-index terms form a square-integrable martingale difference with
respect to `(ℱ, μ)` (`ξ (m + 1)` strongly `ℱ (m + 1)`-measurable, `MemLp (ξ (m + 1)) 2 μ`, and
`μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0`),
`∫ ω, ‖∑ j ∈ Finset.Ioc s k, ξ j ω‖ ^ 2 ∂μ = ∑ j ∈ Finset.Ioc s k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ`. -/
theorem integral_norm_sum_Ioc_sq_eq [IsFiniteMeasure μ]
    {ξ : ℕ → Ω → E}
    (hmeas : ∀ m, StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0)
    {s k : ℕ} (hsk : s ≤ k) :
    ∫ ω, ‖∑ j ∈ Finset.Ioc s k, ξ j ω‖ ^ 2 ∂μ =
      ∑ j ∈ Finset.Ioc s k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ := by
  let d : ℕ → Ω → E := fun m ↦ ξ (m + 1)
  have hd : IsMartingaleDifference d ℱ μ :=
    isMartingaleDifference_iff.mpr ⟨hmeas, fun m ↦ (hL2 m).integrable one_le_two, hzero⟩
  have hw_L2 : ∀ m, MemLp (fun ω ↦ (1 : ℝ) • d m ω) 2 μ := fun m ↦ by
    simpa only [one_smul] using hL2 m
  have hpyth := hd.integral_norm_weightedNoiseSum_sub_sq_eq
    (w := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const) hw_L2 hsk
  have hLHS : ∀ ω, ∑ j ∈ Finset.Ioc s k, ξ j ω =
      weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d k ω -
        weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d s ω := fun ω ↦ by
    rw [weightedNoiseSum_sub_of_le _ _ hsk, sum_Ioc_eq_sum_Ico_succ s k (fun j ↦ ξ j ω)]
    simp [d]
  simp_rw [hLHS, hpyth, one_pow, one_mul]
  rw [sum_Ioc_eq_sum_Ico_succ s k (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)]

private lemma sum_range_sum_Ioc_spiderRefreshIndex_le {q : ℕ} (hq : 0 < q)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j ≤
      ((q - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range N, a j := by
  have hpad : ∀ k ∈ Finset.range N,
      ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j =
        ∑ j ∈ Finset.range N, if j ∈ Finset.Ioc (spiderRefreshIndex q k) k then a j else 0 := by
    intro k hk
    have hsub : Finset.Ioc (spiderRefreshIndex q k) k ⊆ Finset.range N := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  have hsub : (Finset.range N).filter (fun k ↦ j ∈ Finset.Ioc (spiderRefreshIndex q k) k) ⊆
      Finset.Ico j (j + (q - 1)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    have hlen := sub_spiderRefreshIndex_lt hq k
    have hle := spiderRefreshIndex_le q k
    rw [Finset.mem_Ico]
    omega
  calc ∑ _k ∈ (Finset.range N).filter (fun k ↦ j ∈ Finset.Ioc (spiderRefreshIndex q k) k), a j
      ≤ ∑ _k ∈ Finset.Ico j (j + (q - 1)), a j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha j
    _ = ((q - 1 : ℕ) : ℝ) * a j := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- **Deterministic SPIDER window double-counting summability**: for positive refresh period
`0 < q` and a nonnegative summable real sequence `a : ℕ → ℝ`, the windowed partial-sum sequence
`k ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j` is summable. -/
theorem summable_sum_Ioc_spiderRefreshIndex {q : ℕ} (hq : 0 < q)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : Summable a) :
    Summable (fun k ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j) := by
  refine summable_of_sum_range_le
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ ha j)
    (c := (q : ℝ) * ∑' j, a j) fun N ↦ ?_
  have h1 := sum_range_sum_Ioc_spiderRefreshIndex_le hq ha N
  have hq_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ ↦ ha j
  calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j
      ≤ ((q - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range N, a j := h1
    _ ≤ (q : ℝ) * ∑ j ∈ Finset.range N, a j := mul_le_mul_of_nonneg_right hq_le hsum_nonneg
    _ ≤ (q : ℝ) * ∑' j, a j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range N) fun j _ ↦ ha j)
          (Nat.cast_nonneg q)

/-- **Deterministic SPIDER window double-counting bound**: for positive refresh period `0 < q` and
a nonnegative summable sequence `a : ℕ → ℝ`,
`∑' k, (∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j) ≤ (q : ℝ) * ∑' j, a j`. -/
theorem tsum_sum_Ioc_spiderRefreshIndex_le {q : ℕ} (hq : 0 < q)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : Summable a) :
    ∑' k, (∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j) ≤ (q : ℝ) * ∑' j, a j := by
  have hwin := summable_sum_Ioc_spiderRefreshIndex hq ha hsum
  refine le_of_tendsto hwin.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have h1 := sum_range_sum_Ioc_spiderRefreshIndex_le hq ha N
  have hq_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, a j := Finset.sum_nonneg fun j _ ↦ ha j
  calc ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, a j
      ≤ ((q - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range N, a j := h1
    _ ≤ (q : ℝ) * ∑ j ∈ Finset.range N, a j := mul_le_mul_of_nonneg_right hq_le hsum_nonneg
    _ ≤ (q : ℝ) * ∑' j, a j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range N) fun j _ ↦ ha j)
          (Nat.cast_nonneg q)

end ConditionalRecursionAndDoubleCounting

/-! ### SPIDER recursive error process and almost-sure consistency -/

section SpiderMaskedHelpers

private def spiderMaskedIncrement {Ω E : Type*} [Zero E] (q : ℕ) (ξ : ℕ → Ω → E) (j : ℕ) :
    Ω → E :=
  if j % q = 0 then 0 else ξ j

private lemma spiderMaskedIncrement_eq_of_mem_Ioc {Ω E : Type*} [Zero E] {q k j : ℕ}
    (ξ : ℕ → Ω → E) (hj : j ∈ Finset.Ioc (spiderRefreshIndex q k) k) :
    spiderMaskedIncrement q ξ j = ξ j := by
  simp [spiderMaskedIncrement, mod_ne_zero_of_mem_Ioc_spiderRefreshIndex hj]

private lemma spiderMaskedIncrement_hyps {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} {ξ : ℕ → Ω → E}
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0) :
    (∀ m, StronglyMeasurable[ℱ (m + 1)] (spiderMaskedIncrement q ξ (m + 1))) ∧
      (∀ m, MemLp (spiderMaskedIncrement q ξ (m + 1)) 2 μ) ∧
      (∀ m, μ[spiderMaskedIncrement q ξ (m + 1) | ℱ m] =ᵐ[μ] 0) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · by_cases hmod : (m + 1) % q = 0
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte]; exact stronglyMeasurable_zero
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte]; exact hmeas m hmod
  · by_cases hmod : (m + 1) % q = 0
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte]; exact MemLp.zero
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte]; exact hL2 m hmod
  · by_cases hmod : (m + 1) % q = 0
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte, condExp_zero]; rfl
    · simp only [spiderMaskedIncrement, hmod, ↓reduceIte]; exact hzero m hmod

end SpiderMaskedHelpers

section SpiderConsistency

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Exact SPIDER window second-moment identity**: for a periodically reset error sequence
`e : ℕ → Ω → E` with centered square-integrable adapted increments `ξ` on non-refresh steps,
`∫ ω, ‖e k ω‖ ^ 2 ∂μ = ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ`. -/
theorem spider_integral_norm_sq_eq [IsFiniteMeasure μ] {q : ℕ} {e ξ : ℕ → Ω → E}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1))
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0) (k : ℕ) :
    ∫ ω, ‖e k ω‖ ^ 2 ∂μ =
      ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ := by
  obtain ⟨hmeas', hL2', hzero'⟩ := spiderMaskedIncrement_hyps (μ := μ) (ℱ := ℱ) hmeas hL2 hzero
  have hae : (fun ω ↦ ‖e k ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, spiderMaskedIncrement q ξ j ω‖ ^ 2 := by
    filter_upwards [spider_error_ae_eq_sum_Ioc hreset hrec k] with ω hω
    rw [hω]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [spiderMaskedIncrement_eq_of_mem_Ioc ξ hj]
  rw [integral_congr_ae hae,
    integral_norm_sum_Ioc_sq_eq hmeas' hL2' hzero' (spiderRefreshIndex_le q k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [spiderMaskedIncrement_eq_of_mem_Ioc ξ hj]

/-- **SPIDER summable second moments**: under positive refresh period `0 < q`, periodic resets,
centered square-integrable adapted increments on non-refresh steps, and summable incremental
second moments `Summable (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)`, the error second moments are summable
with total sum bounded by `(q : ℝ) * ∑' j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ`. -/
theorem spider_summable_integral_norm_sq [IsFiniteMeasure μ] {q : ℕ} (hq : 0 < q)
    {e ξ : ℕ → Ω → E}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1))
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0)
    (hsum : Summable (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)) :
    Summable (fun k ↦ ∫ ω, ‖e k ω‖ ^ 2 ∂μ) ∧
      (∑' k, ∫ ω, ‖e k ω‖ ^ 2 ∂μ) ≤ (q : ℝ) * ∑' j, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ := by
  have heq : (fun k ↦ ∫ ω, ‖e k ω‖ ^ 2 ∂μ) =
      fun k ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ :=
    funext (spider_integral_norm_sq_eq hreset hrec hmeas hL2 hzero)
  have ha : ∀ j, 0 ≤ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ := fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [heq]
  exact ⟨summable_sum_Ioc_spiderRefreshIndex hq ha hsum,
    tsum_sum_Ioc_spiderRefreshIndex_le hq ha hsum⟩

/-- **SPIDER almost-sure square-summability**: under the hypotheses of
`ProbabilityTheory.spider_summable_integral_norm_sq`, the squared error norm series
`∑ k, ‖e k ω‖ ^ 2` is summable for `μ`-almost every `ω`. -/
theorem spider_ae_summable_norm_sq [IsFiniteMeasure μ] {q : ℕ} (hq : 0 < q)
    {e ξ : ℕ → Ω → E}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1))
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0)
    (hsum : Summable (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ ‖e k ω‖ ^ 2) := by
  have hsum_int := (spider_summable_integral_norm_sq hq hreset hrec hmeas hL2 hzero hsum).1
  have he_int : ∀ k, Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ := fun k ↦ by
    have hwin_L2 : MemLp (fun ω ↦ ∑ j ∈ Finset.Ioc (spiderRefreshIndex q k) k, ξ j ω) 2 μ := by
      refine memLp_finsetSum (Finset.Ioc (spiderRefreshIndex q k) k) fun j hj ↦ ?_
      have hj_pos : 0 < j := by
        rw [Finset.mem_Ioc] at hj; omega
      have hne : j % q ≠ 0 := mod_ne_zero_of_mem_Ioc_spiderRefreshIndex hj
      have hj_eq : (j - 1) + 1 = j := by omega
      have h := hL2 (j - 1) (hj_eq.symm ▸ hne)
      rwa [hj_eq] at h
    exact (hwin_L2.ae_eq (spider_error_ae_eq_sum_Ioc hreset hrec k).symm).integrable_norm_pow
      (by norm_num)
  exact ae_summable_of_nonneg_of_summable_integral he_int
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hsum_int

/-- **SPIDER almost-sure consistency theorem**: under positive refresh period `0 < q`, periodic
resets, centered square-integrable adapted increments on non-refresh steps, and summable
incremental second moments `Summable (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)`, the error norms vanish
almost everywhere: `∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖e k ω‖) atTop (𝓝 0)`. -/
theorem spider_ae_tendsto_norm_zero [IsFiniteMeasure μ] {q : ℕ} (hq : 0 < q)
    {e ξ : ℕ → Ω → E}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1))
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0)
    (hsum : Summable (fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖e k ω‖) atTop (𝓝 0) := by
  filter_upwards [spider_ae_summable_norm_sq hq hreset hrec hmeas hL2 hzero hsum] with ω hω
  have hsq : Tendsto (fun k ↦ ‖e k ω‖ ^ 2) atTop (𝓝 0) := hω.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖e k ω‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **SPIDER almost-sure consistency under incremental step-norm bounds**: if on every non-refresh
step `j % q ≠ 0`, `∫ ω, ‖ξ j ω‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ` with
`Summable (fun j ↦ ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ)`, then the SPIDER error satisfies summable second moments
with `∑' k, ∫ ω, ‖e k ω‖ ^ 2 ∂μ ≤ (q : ℝ) * L ^ 2 * ∑' j, ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ`, almost-sure
square-summability, and almost-sure norm convergence `‖e k ω‖ → 0`. -/
theorem spider_ae_tendsto_norm_zero_of_step_bound [IsFiniteMeasure μ]
    {F : Type*} [SeminormedAddCommGroup F] {q : ℕ} (hq : 0 < q)
    {e ξ : ℕ → Ω → E} {Δ : ℕ → Ω → F} {L : ℝ}
    (hreset : ∀ k, k % q = 0 → e k =ᵐ[μ] 0)
    (hrec : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ (k + 1))
    (hmeas : ∀ m, (m + 1) % q ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1)))
    (hL2 : ∀ m, (m + 1) % q ≠ 0 → MemLp (ξ (m + 1)) 2 μ)
    (hzero : ∀ m, (m + 1) % q ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0)
    (hbound : ∀ j, j % q ≠ 0 → ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ)
    (hΔ_sum : Summable (fun j ↦ ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ)) :
    Summable (fun k ↦ ∫ ω, ‖e k ω‖ ^ 2 ∂μ) ∧
      ((∑' k, ∫ ω, ‖e k ω‖ ^ 2 ∂μ) ≤ (q : ℝ) * L ^ 2 * ∑' j, ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ ‖e k ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖e k ω‖) atTop (𝓝 0)) := by
  let ξ' := spiderMaskedIncrement q ξ
  have hrec' : ∀ k, (k + 1) % q ≠ 0 → e (k + 1) =ᵐ[μ] e k + ξ' (k + 1) := fun k hk ↦ by
    simpa only [ξ', spiderMaskedIncrement, hk, ↓reduceIte] using hrec k hk
  obtain ⟨hmeas', hL2', hzero'⟩ := spiderMaskedIncrement_hyps (μ := μ) (ℱ := ℱ) hmeas hL2 hzero
  have hdom : ∀ j, ∫ ω, ‖ξ' j ω‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ := fun j ↦ by
    by_cases hmod : j % q = 0
    · simp only [ξ', spiderMaskedIncrement, hmod, ↓reduceIte, Pi.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      exact mul_nonneg (sq_nonneg L) (integral_nonneg fun _ ↦ sq_nonneg _)
    · simp only [ξ', spiderMaskedIncrement, hmod, ↓reduceIte]
      exact hbound j hmod
  have hsum' : Summable (fun j ↦ ∫ ω, ‖ξ' j ω‖ ^ 2 ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hdom
      (hΔ_sum.mul_left (L ^ 2))
  have htsum_le : (∑' j, ∫ ω, ‖ξ' j ω‖ ^ 2 ∂μ) ≤ L ^ 2 * ∑' j, ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ := by
    rw [← tsum_mul_left]
    exact hsum'.tsum_le_tsum hdom (hΔ_sum.mul_left (L ^ 2))
  obtain ⟨he_sum, he_tsum⟩ :=
    spider_summable_integral_norm_sq hq hreset hrec'
      (fun m _ ↦ hmeas' m) (fun m _ ↦ hL2' m) (fun m _ ↦ hzero' m) hsum'
  refine ⟨he_sum, ?_,
    spider_ae_summable_norm_sq hq hreset hrec'
      (fun m _ ↦ hmeas' m) (fun m _ ↦ hL2' m) (fun m _ ↦ hzero' m) hsum',
    spider_ae_tendsto_norm_zero hq hreset hrec'
      (fun m _ ↦ hmeas' m) (fun m _ ↦ hL2' m) (fun m _ ↦ hzero' m) hsum'⟩
  calc ∑' k, ∫ ω, ‖e k ω‖ ^ 2 ∂μ
      ≤ (q : ℝ) * ∑' j, ∫ ω, ‖ξ' j ω‖ ^ 2 ∂μ := he_tsum
    _ ≤ (q : ℝ) * (L ^ 2 * ∑' j, ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg q)
    _ = (q : ℝ) * L ^ 2 * ∑' j, ∫ ω, ‖Δ j ω‖ ^ 2 ∂μ := by ring

end SpiderConsistency

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Concrete finite-population mini-batch witness on `Fin 3` with batch size `b = 2`:
for `v i = (i : ℝ)`, the population average is `1`, the exact without-replacement variance is
`1 / 6`, and this is strictly smaller than the with-replacement bound
`((3 : ℝ)⁻¹ * ∑ r, ‖v r - 1‖ ^ 2) / 2 = 1 / 3`. -/
theorem exists_nontrivial_miniBatchAvg_strict_fpc :
    ∃ (S : Finset (Fin 3)) (v : Fin 3 → ℝ) (b : ℕ),
      #S = 3 ∧ b = 2 ∧
      miniBatchAvg v S = 1 ∧
      (Nat.choose #S b : ℝ)⁻¹ *
          ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 = 1 / 6 ∧
      ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) = 1 / 3 ∧
      (Nat.choose #S b : ℝ)⁻¹ *
          ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 <
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) := by
  let S : Finset (Fin 3) := Finset.univ
  let v : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  have hS_card : #S = 3 := by decide
  have havg : miniBatchAvg v S = 1 := by
    rw [miniBatchAvg_def, hS_card, Fin.sum_univ_three]
    norm_num [v, smul_eq_mul]
  have hpop : (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 = 2 / 3 := by
    rw [hS_card, havg, Fin.sum_univ_three]
    norm_num [v]
  have hvar : (Nat.choose #S 2 : ℝ)⁻¹ *
      ∑ B ∈ S.powersetCard 2, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 = 1 / 6 := by
    rw [inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq (by omega)
      (by omega) (by omega) v, hpop, hS_card]
    norm_num
  refine ⟨S, v, 2, hS_card, rfl, havg, hvar, ?_, ?_⟩
  · rw [hpop]; norm_num
  · rw [hvar, hpop]; norm_num

private noncomputable def spiderWitnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def spiderWitnessMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_spiderWitnessMeasure :
    IsProbabilityMeasure spiderWitnessMeasure where
  measure_univ := by
    simp only [spiderWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_spiderWitnessMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂spiderWitnessMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [spiderWitnessMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def spiderWitnessIncrement : ℕ → Bool → ℝ
  | 1, true => 1
  | 1, false => -1
  | _, _ => 0

private def spiderWitnessError : ℕ → Bool → ℝ
  | 1, true => 1
  | 1, false => -1
  | _, _ => 0

/-- Concrete `q = 2` SPIDER refresh-window witness on the nontrivial fair-coin probability space
over `Bool`: the Rademacher increment at step `k = 1` creates a nonzero error with second moment
`∫ ω, ‖e 1 ω‖ ^ 2 ∂μ = 1`, which resets to `0` at the refresh step `k = 2` and converges almost
everywhere to `0`. -/
theorem exists_nontrivial_spider_refresh_window :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (e ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k, k % 2 = 0 → e k = 0) ∧
      (∀ k, (k + 1) % 2 ≠ 0 → e (k + 1) = e k + ξ (k + 1)) ∧
      (∀ m, (m + 1) % 2 ≠ 0 → StronglyMeasurable[ℱ (m + 1)] (ξ (m + 1))) ∧
      (∀ m, (m + 1) % 2 ≠ 0 → MemLp (ξ (m + 1)) 2 μ) ∧
      (∀ m, (m + 1) % 2 ≠ 0 → μ[ξ (m + 1) | ℱ m] =ᵐ[μ] 0) ∧
      e 1 true = 1 ∧ e 1 false = -1 ∧
      (∫ ω, ‖e 1 ω‖ ^ 2 ∂μ) = 1 ∧
      (∫ ω, ‖e 2 ω‖ ^ 2 ∂μ) = 0 ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖e k ω‖) atTop (𝓝 0) := by
  let : IsProbabilityMeasure spiderWitnessMeasure := isProbabilityMeasure_spiderWitnessMeasure
  have hreset : ∀ k, k % 2 = 0 → spiderWitnessError k = 0 := by
    intro k hk
    cases k with
    | zero => ext b; rfl
    | succ m =>
      cases m with
      | zero => omega
      | succ n => ext b; rfl
  have hrec : ∀ k, (k + 1) % 2 ≠ 0 →
      spiderWitnessError (k + 1) = spiderWitnessError k + spiderWitnessIncrement (k + 1) := by
    intro k hk
    cases k with
    | zero =>
      ext b; cases b <;> simp [spiderWitnessError, spiderWitnessIncrement]
    | succ m =>
      cases m with
      | zero => omega
      | succ n =>
        ext b; simp [spiderWitnessError, spiderWitnessIncrement]
  have hmeas : ∀ m, (m + 1) % 2 ≠ 0 →
      StronglyMeasurable[spiderWitnessFiltration (m + 1)] (spiderWitnessIncrement (m + 1)) :=
    fun _ _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  have hL2 : ∀ m, (m + 1) % 2 ≠ 0 →
      MemLp (spiderWitnessIncrement (m + 1)) 2 spiderWitnessMeasure := fun m _ ↦ by
    refine MemLp.of_bound
      ((@Measurable.of_discrete Bool ℝ ⊤ _ _ _).aestronglyMeasurable) 1 (ae_of_all _ fun b ↦ ?_)
    cases m with
    | zero => cases b <;> simp [spiderWitnessIncrement]
    | succ n => simp [spiderWitnessIncrement]
  have hzero : ∀ m, (m + 1) % 2 ≠ 0 →
      spiderWitnessMeasure[spiderWitnessIncrement (m + 1) | spiderWitnessFiltration m] =ᵐ[
        spiderWitnessMeasure] 0 := by
    intro m _
    cases m with
    | zero =>
      change spiderWitnessMeasure[spiderWitnessIncrement 1 | ⊥] =ᵐ[spiderWitnessMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by
        rw [integral_spiderWitnessMeasure]
        simp only [spiderWitnessIncrement, Pi.zero_apply]
        norm_num
    | succ n =>
      rw [show spiderWitnessIncrement (n + 2) = 0 by ext b; rfl, condExp_zero]
  have hsum : Summable (fun j ↦ ∫ ω, ‖spiderWitnessIncrement j ω‖ ^ 2 ∂spiderWitnessMeasure) := by
    refine summable_of_ne_finset_zero (s := {1}) fun j hj ↦ ?_
    have hj1 : j ≠ 1 := Finset.notMem_singleton.mp hj
    have hfn : spiderWitnessIncrement j = 0 := by
      ext b; cases j with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact (hj1 rfl).elim
        | succ n => rfl
    simp [hfn]
  have hint1 : ∫ ω, ‖spiderWitnessError 1 ω‖ ^ 2 ∂spiderWitnessMeasure = 1 := by
    rw [integral_spiderWitnessMeasure]
    norm_num [spiderWitnessError]
  have hint2 : ∫ ω, ‖spiderWitnessError 2 ω‖ ^ 2 ∂spiderWitnessMeasure = 0 := by
    rw [integral_spiderWitnessMeasure]
    norm_num [spiderWitnessError]
  refine ⟨spiderWitnessMeasure, spiderWitnessFiltration, spiderWitnessError,
    spiderWitnessIncrement, isProbabilityMeasure_spiderWitnessMeasure,
    hreset, hrec, hmeas, hL2, hzero, rfl, rfl, hint1, hint2,
    spider_ae_tendsto_norm_zero (by omega)
      (fun k hk ↦ (hreset k hk).eventuallyEq)
      (fun k hk ↦ (hrec k hk).eventuallyEq) hmeas hL2 hzero hsum⟩

end Witnesses

end ProbabilityTheory
