module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg

import PaperLib.Probability.Kernel.ProcessCondDensity

/-!
# Lenglart Predictable Domination and Quadratic Variation Stabilization

This module establishes the Lenglart predictable-truncation domination theorem and the
equivalence in probability between optional and predictable quadratic variations for
square-integrable martingale difference arrays under `ProbabilityTheory.IsCondLindebergArray`:

1. **Lenglart predictable-truncation domination**
   (`ProbabilityTheory.tendsto_measureReal_sum_nonneg_ge_zero_of_condExp`):
   predictable stopping truncation converts convergence in probability of cumulative conditional
   expectations of nonnegative integrable increments to convergence in probability of the sums.
2. **Row-maximum negligibility**
   (`ProbabilityTheory.tendsto_measureReal_fold_max_abs_ge_zero_of_condLindeberg`):
   under `ProbabilityTheory.IsCondLindebergArray`, row maxima `max_{j < k n} |ξ n j|` converge
   to `0` in `(P n)`-probability.
3. **Quadratic variation stabilization**
   (`ProbabilityTheory.tendsto_measureReal_sum_sq_sub_rowPredictableQuadVar_zero`):
   under `ProbabilityTheory.IsCondLindebergArray` and tightness in probability of
   `ProbabilityTheory.rowPredictableQuadVar`, the optional quadratic variation
   `∑ j ∈ Finset.range (k n), ξ n j ^ 2` and predictable quadratic variation
   `rowPredictableQuadVar ξ ℱ k P n` agree up to `o_P(1)`.

## Main declarations

* `ProbabilityTheory.fold_max_zero_nonneg`, `ProbabilityTheory.fold_max_zero_le`,
  `ProbabilityTheory.le_fold_max_zero`
* `ProbabilityTheory.tendsto_measureReal_sum_nonneg_ge_zero_of_condExp`
* `ProbabilityTheory.tendsto_measureReal_fold_max_abs_ge_zero_of_condLindeberg`
* `ProbabilityTheory.tendsto_measureReal_sum_sq_sub_rowPredictableQuadVar_zero`

## References

* Ramon van den Akker, Bas J. M. Werker, Bo Zhou, *Local Asymptotic Normality for Multi-Armed
  Bandits*, arXiv:2512.12192 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

/-- Nonnegativity of `Finset.fold max 0`. -/
theorem fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

/-- Upper bound for `Finset.fold max 0`. -/
theorem fold_max_zero_le {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Pointwise domination by `Finset.fold max 0`. -/
theorem le_fold_max_zero {α : Type*} {s : Finset α} (f : α → ℝ) {j : α} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma sum_indicator_prefix_le_ml {v : ℕ → ℝ} {m : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ j < m, 0 ≤ v j) :
    ∑ j ∈ Finset.range m,
      (if ∑ r ∈ Finset.range (j + 1), v r ≤ K then (1 : ℝ) else 0) * v j ≤ K := by
  induction m with
  | zero => simp [hK]
  | succ m ih =>
    by_cases hlast : ∑ r ∈ Finset.range (m + 1), v r ≤ K
    · refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hlast
      have hsub : ∑ r ∈ Finset.range (j + 1), v r ≤ K :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
          fun r hr _ ↦ hv r (Finset.mem_range.mp hr)).trans hlast
      rw [ite_eq_left hsub, one_mul]
    · rw [Finset.sum_range_succ, ite_eq_right hlast, zero_mul, add_zero]
      exact ih fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)

end Helpers

section LenglartAndQuadVar

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Lenglart predictable-truncation domination**: if `Y n j` is an array of
`P n`-a.e.-nonnegative integrable increments whose cumulative conditional expectations
`∑ j ∈ Finset.range (k n), (P n)[Y n j | ℱ n j]` converge to `0` in `(P n)`-probability, then
the sums `∑ j ∈ Finset.range (k n), Y n j` converge to `0` in `(P n)`-probability. -/
theorem tendsto_measureReal_sum_nonneg_ge_zero_of_condExp
    {Y : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hY_int : ∀ n, ∀ j < k n, Integrable (Y n j) (P n))
    (hY_nn : ∀ n, ∀ j < k n, 0 ≤ᵐ[P n] Y n j)
    (hV : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
      ((P n)[Y n j | ℱ n j]) ω}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ ∑ j ∈ Finset.range (k n), Y n j ω})
      atTop (𝓝 0) := by
  intro η hη
  rw [Metric.tendsto_nhds]; intro ζ hζ
  let δ : ℝ := ζ * η / 4
  have hδ : 0 < δ := by positivity
  let w : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ max 0 (((P n)[Y n j | ℱ n j]) ω)
  have hw_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (w n j) :=
    (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hw_ae (n : ℕ) {j : ℕ} (hj : j < k n) : w n j =ᵐ[P n] (P n)[Y n j | ℱ n j] :=
    (condExp_nonneg (hY_nn n j hj)).mono fun _ hω ↦ max_eq_right hω
  let H : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ then 1 else 0
  have hH_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (H n j) := by
    have hs : MeasurableSet[ℱ n j] {ω | ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ} :=
      (Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        (hw_sm n r).mono ((ℱ n).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))).measurable
        measurableSet_Iic
    have heq : H n j = {ω | ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ}.indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ <;> simp [H, hω]
    rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator hs
  have hH_abs (n j : ℕ) (ω : Ω n) : ‖H n j ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ <;> simp [H, hω]
  have hH_nn (n j : ℕ) (ω : Ω n) : 0 ≤ H n j ω := by
    by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ <;> simp [H, hω]
  have hV_w_ae (n : ℕ) :
      (fun ω ↦ ∑ j ∈ Finset.range (k n), ((P n)[Y n j | ℱ n j]) ω) =ᵐ[P n]
        fun ω ↦ ∑ j ∈ Finset.range (k n), w n j ω := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n, ((P n)[Y n j.val | ℱ n j.val]) ω = w n j.val ω :=
      fun j ↦ (hw_ae n j.isLt).symm
    filter_upwards [eventually_all.mpr hall] with ω hω
    exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  filter_upwards [(hV δ hδ).eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))] with n hnV
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let S_tr : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), H n j ω * Y n j ω
  have hHY_int (j : ℕ) (hj : j ∈ Finset.range (k n)) :
      Integrable (fun ω ↦ H n j ω * Y n j ω) (P n) :=
    (hY_int n j (Finset.mem_range.mp hj)).bdd_mul
      ((hH_sm n j).mono ((ℱ n).le j)).aestronglyMeasurable (.of_forall (hH_abs n j))
  have hStr_int : Integrable S_tr (P n) := integrable_finsetSum _ hHY_int
  have hStr_nn : 0 ≤ᵐ[P n] S_tr := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n, 0 ≤ H n j.val ω * Y n j.val ω := fun j ↦
      (hY_nn n j.val j.isLt).mono fun ω hω ↦ mul_nonneg (hH_nn n j.val ω) hω
    filter_upwards [eventually_all.mpr hall] with ω hω
    exact Finset.sum_nonneg fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  have hStr_le : ∫ ω, S_tr ω ∂P n ≤ δ := by
    have hterm_eq (j : ℕ) (hj : j ∈ Finset.range (k n)) :
        ∫ ω, H n j ω * Y n j ω ∂P n = ∫ ω, H n j ω * w n j ω ∂P n := by
      have hjk : j < k n := Finset.mem_range.mp hj
      have hpull : (P n)[fun ω ↦ H n j ω * Y n j ω | ℱ n j] =ᵐ[P n]
          fun ω ↦ H n j ω * ((P n)[Y n j | ℱ n j]) ω :=
        condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) ((ℱ n).le j) (hH_sm n j)
          (hY_int n j hjk) 1 (.of_forall (hH_abs n j))
      rw [← integral_condExp ((ℱ n).le j)]
      refine integral_congr_ae ?_
      filter_upwards [hpull, hw_ae n hjk] with ω hp hw
      rw [hp, hw]
    rw [integral_finsetSum _ hHY_int, Finset.sum_congr rfl hterm_eq]
    have hHw_int (j : ℕ) (hj : j ∈ Finset.range (k n)) :
        Integrable (fun ω ↦ H n j ω * w n j ω) (P n) :=
      (integrable_condExp.bdd_mul ((hH_sm n j).mono ((ℱ n).le j)).aestronglyMeasurable
        (.of_forall (hH_abs n j))).congr
        ((hw_ae n (Finset.mem_range.mp hj)).symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [← integral_finsetSum _ hHw_int]
    exact (integral_mono (integrable_finsetSum _ hHw_int) (integrable_const δ) fun ω ↦
      sum_indicator_prefix_le_ml hδ.le fun j _ ↦ le_max_left _ _).trans_eq (by simp)
  let E_tr : Set (Ω n) := {ω | η ≤ S_tr ω}
  have hE_tr : NullMeasurableSet E_tr (P n) :=
    hStr_int.aemeasurable.nullMeasurable measurableSet_Ici
  have hmarkov : (P n).real E_tr ≤ ζ / 4 := by
    have hle : (P n).real E_tr * η ≤ δ := by
      calc (P n).real E_tr * η
          = ∫ _ in E_tr, η ∂P n := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in E_tr, S_tr ω ∂P n :=
            setIntegral_mono_on₀ (integrable_const _) hStr_int.integrableOn hE_tr fun _ hω ↦ hω
        _ ≤ ∫ ω, S_tr ω ∂P n := setIntegral_le_integral hStr_int hStr_nn
        _ ≤ δ := hStr_le
    linarith [(le_div_iff₀ hη).mpr hle, show δ / η = ζ / 4 by dsimp [δ]; field_simp]
  let B : Set (Ω n) := {ω | δ < ∑ r ∈ Finset.range (k n), w n r ω}
  have hB_le : (P n).real B ≤ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
      ((P n)[Y n j | ℱ n j]) ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hV_w_ae n] with ω hω hlt
    rw [hω]; exact hlt.le
  have hsub : {ω | η ≤ ∑ j ∈ Finset.range (k n), Y n j ω} ⊆ E_tr ∪ B := by
    intro ω hω
    by_cases hA : ∑ r ∈ Finset.range (k n), w n r ω ≤ δ
    · left
      have hS_eq : S_tr ω = ∑ j ∈ Finset.range (k n), Y n j ω :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hsub_le : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ δ :=
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
              fun _ _ _ ↦ le_max_left _ _).trans hA
          simp [H, hsub_le]
      simpa only [E_tr, Set.mem_ofPred_eq, hS_eq] using hω
    · exact Or.inr (lt_of_not_ge hA)
  calc (P n).real {ω | η ≤ ∑ j ∈ Finset.range (k n), Y n j ω}
      ≤ (P n).real E_tr + (P n).real B :=
        (measureReal_mono hsub).trans (measureReal_union_le E_tr B)
    _ < ζ / 4 + ζ / 4 := add_lt_add_of_le_of_lt hmarkov (hB_le.trans_lt hnV)
    _ < ζ := by linarith

/-- **Row-maximum negligibility under `ProbabilityTheory.IsCondLindebergArray`**: if a real
square-integrable martingale difference array `ξ` satisfies `IsCondLindebergArray ξ ℱ k P`, then
`max_{j < k n} |ξ n j| → 0` in `(P n)`-probability. -/
theorem tendsto_measureReal_fold_max_abs_ge_zero_of_condLindeberg
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hL : IsCondLindebergArray ξ ℱ k P) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) := by
  have hL_iff := isCondLindebergArray_iff.mp hL
  intro ε hε
  let Y : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    ξ n j ω ^ 2 * Set.indicator {ω' | ε / 2 < |ξ n j ω'|} 1 ω
  have hY_sm (n : ℕ) {j : ℕ} (hj : j < k n) : StronglyMeasurable[ℱ n (j + 1)] (Y n j) := by
    have hsm := hξ.stronglyMeasurable n hj
    have hs : MeasurableSet[ℱ n (j + 1)] {ω' | ε / 2 < |ξ n j ω'|} :=
      (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
    exact (hsm.pow 2).mul ((@stronglyMeasurable_const _ _ (ℱ n (j + 1)) _ _).indicator hs)
  have hY_int (n : ℕ) {j : ℕ} (hj : j < k n) : Integrable (Y n j) (P n) := by
    refine (hξ.integrable_sq n hj).mono'
      ((hY_sm n hj).mono ((ℱ n).le (j + 1))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Y]; rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
    split_ifs
    · simp [abs_of_nonneg (sq_nonneg (ξ n j ω))]
    · simp [sq_nonneg (ξ n j ω)]
  have hY_sum := tendsto_measureReal_sum_nonneg_ge_zero_of_condExp
    (fun n _ hj ↦ hY_int n hj)
    (fun _ _ _ ↦ .of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _))
    (fun δ hδ ↦ hL_iff (ε / 2) (half_pos hε) δ hδ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (hY_sum ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε)))
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hfold_lt : (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) < ε := by
    refine (fold_max_zero_le _ (half_pos hε).le fun j hj ↦ ?_).trans_lt (half_lt_self hε)
    by_contra! hj_gt
    have hY_gt : (ε / 2) ^ 2 < Y n j ω := by
      have hmem : ω ∈ {ω' | ε / 2 < |ξ n j ω'|} := hj_gt
      dsimp only [Y]; rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ← sq_abs (ξ n j ω)]
      nlinarith [abs_nonneg (ξ n j ω)]
    have hY_sum_ge : Y n j ω ≤ ∑ r ∈ Finset.range (k n), Y n r ω :=
      Finset.single_le_sum (f := fun r ↦ Y n r ω) (fun r _ ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)) hj
    linarith
  exact not_le_of_gt hfold_lt hω

/-- **Optional-versus-predictable quadratic variation equivalence in probability**: if `ξ` is a
real square-integrable martingale difference array satisfying
`ProbabilityTheory.IsCondLindebergArray` and whose `rowPredictableQuadVar` is tight in
`(P n)`-probability, then `∑ j < k n, ξ n j ^ 2 - rowPredictableQuadVar ξ ℱ k P n → 0` in
`(P n)`-probability. -/
theorem tendsto_measureReal_sum_sq_sub_rowPredictableQuadVar_zero
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hL : IsCondLindebergArray ξ ℱ k P)
    (hV_tight : ∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ≤ ζ) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
      |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 - rowPredictableQuadVar ξ ℱ k P n ω|})
      atTop (𝓝 0) := by
  have hL_iff := isCondLindebergArray_iff.mp hL
  intro η hη
  rw [Metric.tendsto_nhds]; intro ζ hζ
  obtain ⟨M, hM, hMV⟩ := hV_tight (ζ / 4) (by positivity)
  let δ : ℝ := Real.sqrt ((ζ / 16) * (η / 3) ^ 2 / M)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 * M = (ζ / 16) * (η / 3) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hM.ne']
  let ξ_tr : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if |ξ n j ω| ≤ δ then ξ n j ω else 0
  have hξ_tr_sm (n : ℕ) {j : ℕ} (hj : j < k n) : StronglyMeasurable[ℱ n (j + 1)] (ξ_tr n j) := by
    have hsm := hξ.stronglyMeasurable n hj
    have hs : MeasurableSet[ℱ n (j + 1)] {ω | |ξ n j ω| ≤ δ} :=
      (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Iic
    have heq : ξ_tr n j = {ω | |ξ n j ω| ≤ δ}.indicator (ξ n j) := by
      ext ω; by_cases h : |ξ n j ω| ≤ δ <;> simp [ξ_tr, h]
    rw [heq]; exact hsm.indicator hs
  have hξ_tr_abs (n j : ℕ) (ω : Ω n) : |ξ_tr n j ω| ≤ δ := by
    dsimp [ξ_tr]; split_ifs with h
    · exact h
    · simpa using hδ.le
  have hξ_tr_sq_mem (n : ℕ) {j : ℕ} (hj : j < k n) :
      MemLp (fun ω ↦ ξ_tr n j ω ^ 2) 2 (P n) :=
    MemLp.of_bound (((hξ_tr_sm n hj).pow 2).mono ((ℱ n).le (j + 1))).aestronglyMeasurable (δ ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hξ_tr_abs n j ω) 2)
  let Y_tail : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    ξ n j ω ^ 2 * Set.indicator {ω' | δ < |ξ n j ω'|} 1 ω
  have hY_tail_sm (n : ℕ) {j : ℕ} (hj : j < k n) :
      StronglyMeasurable[ℱ n (j + 1)] (Y_tail n j) := by
    have hsm := hξ.stronglyMeasurable n hj
    have hs : MeasurableSet[ℱ n (j + 1)] {ω' | δ < |ξ n j ω'|} :=
      (continuous_abs.comp_stronglyMeasurable hsm).measurable measurableSet_Ioi
    exact (hsm.pow 2).mul ((@stronglyMeasurable_const _ _ (ℱ n (j + 1)) _ _).indicator hs)
  have hY_tail_int (n : ℕ) {j : ℕ} (hj : j < k n) : Integrable (Y_tail n j) (P n) := by
    refine (hξ.integrable_sq n hj).mono'
      ((hY_tail_sm n hj).mono ((ℱ n).le (j + 1))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Y_tail]; rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
    split_ifs
    · simp [abs_of_nonneg (sq_nonneg (ξ n j ω))]
    · simp [sq_nonneg (ξ n j ω)]
  have htail_sum := tendsto_measureReal_sum_nonneg_ge_zero_of_condExp
    (fun n _ hj ↦ hY_tail_int n hj)
    (fun _ _ _ ↦ .of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _))
    (fun d hd ↦ hL_iff δ hδ d hd)
  have htail_ce := hL_iff δ hδ (η / 3) (by positivity)
  have htail_prob := htail_sum (η / 3) (by positivity)
  let V_tr : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    ξ_tr n j ω ^ 2 - ((P n)[fun ω' ↦ ξ_tr n j ω' ^ 2 | ℱ n j]) ω
  have hV_tr_mda : IsMartingaleDiffArray V_tr ℱ k P :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      have hsq_sm : StronglyMeasurable[ℱ n (j + 1)] (fun ω ↦ ξ_tr n j ω ^ 2) :=
        (hξ_tr_sm n hj).pow 2
      have hsq_mem := hξ_tr_sq_mem n hj
      have hce_sm : StronglyMeasurable[ℱ n (j + 1)]
          ((P n)[fun ω' ↦ ξ_tr n j ω' ^ 2 | ℱ n j]) :=
        stronglyMeasurable_condExp.mono ((ℱ n).mono (Nat.le_succ j))
      have hce_mem : MemLp ((P n)[fun ω' ↦ ξ_tr n j ω' ^ 2 | ℱ n j]) 2 (P n) :=
        hsq_mem.condExp one_le_two
      refine ⟨hsq_sm.sub hce_sm, hsq_mem.sub hce_mem,
        (hsq_mem.integrable one_le_two).sub (hce_mem.integrable one_le_two), ?_⟩
      refine (condExp_sub (hsq_mem.integrable one_le_two) (hce_mem.integrable one_le_two)
        (ℱ n j)).trans ?_
      filter_upwards [condExp_condExp_of_le (μ := P n) (f := fun ω' ↦ ξ_tr n j ω' ^ 2)
        (le_refl (ℱ n j)) ((ℱ n).le j)] with ω hω
      simp [Pi.sub_apply, hω]
  let w : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    max 0 (((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω)
  have hw_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (w n j) :=
    (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hw_ae (n j : ℕ) : w n j =ᵐ[P n] (P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j] :=
    (condExp_nonneg (μ := P n) (m := ℱ n j) (.of_forall fun _ ↦ sq_nonneg _)).mono
      fun _ hω ↦ max_eq_right hω
  let H : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M then 1 else 0
  have hH_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (H n j) := by
    have hs : MeasurableSet[ℱ n j] {ω | ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M} :=
      (Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        (hw_sm n r).mono ((ℱ n).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))).measurable
        measurableSet_Iic
    have heq : H n j = {ω | ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M}.indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M <;> simp [H, hω]
    rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator hs
  have hH_abs (n j : ℕ) (ω : Ω n) : |H n j ω| ≤ 1 := by
    by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M <;> simp [H, hω]
  have hH_sq (n j : ℕ) (ω : Ω n) : H n j ω ^ 2 = H n j ω := by
    by_cases hω : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M <;> simp [H, hω]
  have hHV_mda : IsMartingaleDiffArray (fun n j ω ↦ H n j ω * V_tr n j ω) ℱ k P :=
    hV_tr_mda.bdd_mul (fun n j _ ↦ hH_sm n j) (fun n j _ ↦ ⟨1, hH_abs n j⟩)
  filter_upwards [hMV, htail_ce.eventually (gt_mem_nhds (by positivity : 0 < ζ / 4)),
    htail_prob.eventually (gt_mem_nhds (by positivity : 0 < ζ / 4))] with n hnMV hnce hnprob
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let S_tr : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), H n j ω * V_tr n j ω
  have hStr_mem : MemLp S_tr 2 (P n) :=
    memLp_finsetSum _ fun j hj ↦ hHV_mda.memLp n (Finset.mem_range.mp hj)
  have hStr_int : ∫ ω, S_tr ω ^ 2 ∂P n ≤ δ ^ 2 * M := by
    rw [hHV_mda.integral_sum_sq_eq n]
    simp only [rowPredictableQuadVar_def]
    have hstep (j : Fin (k n)) :
        (P n)[fun ω' ↦ (H n j.val ω' * V_tr n j.val ω') ^ 2 | ℱ n j.val] ≤ᵐ[P n]
          fun ω' ↦ δ ^ 2 * (H n j.val ω' * w n j.val ω') := by
      have hsq_tr_le : (fun ω' ↦ ξ_tr n j.val ω' ^ 4) ≤ fun ω' ↦ δ ^ 2 * ξ_tr n j.val ω' ^ 2 := by
        intro ω'
        have hab : ξ_tr n j.val ω' ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (ξ_tr n j.val ω')]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξ_tr_abs n j.val ω') 2
        calc ξ_tr n j.val ω' ^ 4 = ξ_tr n j.val ω' ^ 2 * ξ_tr n j.val ω' ^ 2 := by ring
          _ ≤ δ ^ 2 * ξ_tr n j.val ω' ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
      have hsq_mem := hξ_tr_sq_mem n j.isLt
      have hsq_sub := condExp_sub_condExp_sq_ae_le ((ℱ n).le j.val) hsq_mem
      have hce_tr_le_ξ : (P n)[fun ω' ↦ ξ_tr n j.val ω' ^ 2 | ℱ n j.val] ≤ᵐ[P n]
          (P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val] :=
        condExp_mono (hsq_mem.integrable one_le_two) (hξ.integrable_sq n j.isLt)
          (.of_forall fun ω' ↦ by dsimp [ξ_tr]; split_ifs <;> simp [sq_nonneg])
      have hV2_le : (P n)[fun ω' ↦ V_tr n j.val ω' ^ 2 | ℱ n j.val] ≤ᵐ[P n]
          fun ω' ↦ δ ^ 2 * w n j.val ω' := by
        have h4_le : (P n)[fun ω' ↦ (ξ_tr n j.val ω' ^ 2) ^ 2 | ℱ n j.val] ≤ᵐ[P n]
            fun ω' ↦ δ ^ 2 * ((P n)[fun ω' ↦ ξ_tr n j.val ω' ^ 2 | ℱ n j.val]) ω' := by
          have hint4 : Integrable (fun ω' ↦ (ξ_tr n j.val ω' ^ 2) ^ 2) (P n) :=
            hsq_mem.integrable_sq
          have hint_d : Integrable (fun ω' ↦ δ ^ 2 * ξ_tr n j.val ω' ^ 2) (P n) :=
            (hsq_mem.integrable one_le_two).const_mul _
          filter_upwards [condExp_mono hint4 hint_d (.of_forall fun ω' ↦ by
            simpa only [show (ξ_tr n j.val ω' ^ 2) ^ 2 = ξ_tr n j.val ω' ^ 4 by ring] using
              hsq_tr_le ω'),
            condExp_smul (μ := P n) (δ ^ 2) (fun ω' ↦ ξ_tr n j.val ω' ^ 2) (ℱ n j.val)]
            with ω' h1 h2
          exact h1.trans_eq h2
        filter_upwards [hsq_sub, h4_le, hce_tr_le_ξ, hw_ae n j.val] with ω' h1 h2 h3 h4
        calc ((P n)[fun ω'' ↦ V_tr n j.val ω'' ^ 2 | ℱ n j.val]) ω'
            ≤ ((P n)[fun ω'' ↦ (ξ_tr n j.val ω'' ^ 2) ^ 2 | ℱ n j.val]) ω' := h1
          _ ≤ δ ^ 2 * ((P n)[fun ω'' ↦ ξ_tr n j.val ω'' ^ 2 | ℱ n j.val]) ω' := h2
          _ ≤ δ ^ 2 * ((P n)[fun ω'' ↦ ξ n j.val ω'' ^ 2 | ℱ n j.val]) ω' :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = δ ^ 2 * w n j.val ω' := by rw [h4]
      filter_upwards [hV_tr_mda.condExp_bdd_mul_sq_ae_eq j.isLt (hH_sm n j.val) (hH_abs n j.val),
        hV2_le] with ω' hpull hbd
      rw [hpull, hH_sq]
      have hH_nn : 0 ≤ H n j.val ω' := by dsimp [H]; split_ifs <;> norm_num
      calc H n j.val ω' * ((P n)[fun ω'' ↦ V_tr n j.val ω'' ^ 2 | ℱ n j.val]) ω'
          ≤ H n j.val ω' * (δ ^ 2 * w n j.val ω') := mul_le_mul_of_nonneg_left hbd hH_nn
        _ = δ ^ 2 * (H n j.val ω' * w n j.val ω') := by ring
    have hsum_ae : (fun ω ↦ ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ (H n j ω' * V_tr n j ω') ^ 2 | ℱ n j]) ω) ≤ᵐ[P n]
        fun ω ↦ δ ^ 2 * ∑ j ∈ Finset.range (k n), H n j ω * w n j ω := by
      filter_upwards [eventually_all.mpr hstep] with ω hω
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hintL : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n),
        ((P n)[fun ω' ↦ (H n j ω' * V_tr n j ω') ^ 2 | ℱ n j]) ω) (P n) :=
      integrable_finsetSum _ fun _ _ ↦ integrable_condExp
    have hHw_le (ω : Ω n) : δ ^ 2 * ∑ j ∈ Finset.range (k n), H n j ω * w n j ω ≤ δ ^ 2 * M :=
      mul_le_mul_of_nonneg_left (sum_indicator_prefix_le_ml hM.le fun _ _ ↦ le_max_left _ _)
        (sq_nonneg _)
    exact (integral_mono_ae hintL (integrable_const (δ ^ 2 * M))
      (hsum_ae.mono fun ω hω ↦ hω.trans (hHw_le ω))).trans_eq (by simp)
  let E_tr : Set (Ω n) := {ω | η / 3 ≤ |S_tr ω|}
  have hE_tr_null : NullMeasurableSet E_tr (P n) :=
    (continuous_abs.measurable.comp_aemeasurable hStr_mem.aemeasurable).nullMeasurable
      measurableSet_Ici
  have hmarkov : (P n).real E_tr ≤ ζ / 4 := by
    have hStr_sq : Integrable (fun ω ↦ S_tr ω ^ 2) (P n) := hStr_mem.integrable_sq
    have hle : (P n).real E_tr * (η / 3) ^ 2 ≤ δ ^ 2 * M := by
      calc (P n).real E_tr * (η / 3) ^ 2
          = ∫ _ in E_tr, (η / 3) ^ 2 ∂P n := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in E_tr, S_tr ω ^ 2 ∂P n :=
            setIntegral_mono_on₀ (integrable_const _) hStr_sq.integrableOn hE_tr_null fun ω hω ↦ by
              rw [← sq_abs (S_tr ω)]; exact pow_le_pow_left₀ (by positivity) hω 2
        _ ≤ ∫ ω, S_tr ω ^ 2 ∂P n := setIntegral_le_integral hStr_sq (.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ δ ^ 2 * M := hStr_int
    rw [hδ_sq] at hle
    have hpos : (0 : ℝ) < (η / 3) ^ 2 := by positivity
    nlinarith [(le_div_iff₀ hpos).mpr hle,
      show (ζ / 16 * (η / 3) ^ 2) / (η / 3) ^ 2 = ζ / 16 by field_simp]
  have hcond_split (j : Fin (k n)) : (P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val] =ᵐ[P n]
      fun ω' ↦ ((P n)[fun ω'' ↦ ξ_tr n j.val ω'' ^ 2 | ℱ n j.val]) ω' +
        ((P n)[Y_tail n j.val | ℱ n j.val]) ω' := by
    have hsq_eq : (fun ω' ↦ ξ n j.val ω' ^ 2) =
        (fun ω' ↦ ξ_tr n j.val ω' ^ 2) + Y_tail n j.val := by
      ext ω'; dsimp [ξ_tr, Y_tail, Pi.add_apply]; rw [Set.indicator_apply]
      by_cases h : |ξ n j.val ω'| ≤ δ
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    rw [hsq_eq]
    exact condExp_add ((hξ_tr_sq_mem n j.isLt).integrable one_le_two) (hY_tail_int n j.isLt)
        (ℱ n j.val)
  have hce_nn_ae (j : Fin (k n)) : 0 ≤ᵐ[P n] (P n)[Y_tail n j.val | ℱ n j.val] :=
    condExp_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _))
  have hgood_ae : ∀ᵐ ω ∂P n, ∀ j : Fin (k n),
      w n j.val ω = ((P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω ∧
      ((P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω =
        ((P n)[fun ω'' ↦ ξ_tr n j.val ω'' ^ 2 | ℱ n j.val]) ω +
        ((P n)[Y_tail n j.val | ℱ n j.val]) ω ∧
      0 ≤ ((P n)[Y_tail n j.val | ℱ n j.val]) ω := by
    refine eventually_all.mpr fun j ↦ ?_
    filter_upwards [hw_ae n j.val, hcond_split j, hce_nn_ae j] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let Bad : Set (Ω n) := {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ∪
    E_tr ∪ {ω | η / 3 ≤ ∑ j ∈ Finset.range (k n), Y_tail n j ω} ∪
    {ω | η / 3 ≤ ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω}
  have hBad_lt : (P n).real Bad < ζ := by
    let B₁ := {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω}
    let B₃ := {ω | η / 3 ≤ ∑ j ∈ Finset.range (k n), Y_tail n j ω}
    let B₄ := {ω | η / 3 ≤ ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω}
    linarith [measureReal_union_le (μ := P n) (B₁ ∪ E_tr ∪ B₃) B₄,
      measureReal_union_le (μ := P n) (B₁ ∪ E_tr) B₃,
      measureReal_union_le (μ := P n) B₁ E_tr, hnMV, hmarkov, hnprob, hnce]
  have hsub_ae : ∀ᵐ ω ∂P n, ω ∈ {ω | η ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 -
      rowPredictableQuadVar ξ ℱ k P n ω|} → ω ∈ Bad := by
    filter_upwards [hgood_ae] with ω hω htarget
    by_contra hnotBad
    simp only [Bad, E_tr, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnotBad
    rcases hnotBad with ⟨⟨⟨hV_lt, hE_lt⟩, hYt_lt⟩, hce_lt⟩
    have hw_sum_le : ∑ r ∈ Finset.range (k n), w n r ω ≤ M := by
      have heq : ∑ r ∈ Finset.range (k n), w n r ω = rowPredictableQuadVar ξ ℱ k P n ω := by
        rw [rowPredictableQuadVar_def]
        exact Finset.sum_congr rfl fun r hr ↦ (hω ⟨r, Finset.mem_range.mp hr⟩).1
      linarith
    have hStr_eq : S_tr ω = ∑ j ∈ Finset.range (k n), V_tr n j ω :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hsub : ∑ r ∈ Finset.range (j + 1), w n r ω ≤ M :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
            fun _ _ _ ↦ le_max_left _ _).trans hw_sum_le
        simp [H, hsub]
    have hsplit : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 - rowPredictableQuadVar ξ ℱ k P n ω =
        S_tr ω + ∑ j ∈ Finset.range (k n), Y_tail n j ω -
          ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω := by
      rw [hStr_eq, rowPredictableQuadVar_def]
      have h1 : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 =
          ∑ j ∈ Finset.range (k n), ξ_tr n j ω ^ 2 + ∑ j ∈ Finset.range (k n), Y_tail n j ω := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [ξ_tr, Y_tail]; rw [Set.indicator_apply]
        by_cases h : |ξ n j ω| ≤ δ
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      have h2 : ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω =
          ∑ j ∈ Finset.range (k n), ((P n)[fun ω'' ↦ ξ_tr n j ω'' ^ 2 | ℱ n j]) ω +
          ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ (hω ⟨j, Finset.mem_range.mp hj⟩).2.1
      rw [h1, h2]
      dsimp [V_tr]
      simp only [Finset.sum_sub_distrib]
      ring
    have hYt_nn : 0 ≤ ∑ j ∈ Finset.range (k n), Y_tail n j ω :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
    have hce_nn : 0 ≤ ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω :=
      Finset.sum_nonneg fun j hj ↦ (hω ⟨j, Finset.mem_range.mp hj⟩).2.2
    have htri : |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 -
        rowPredictableQuadVar ξ ℱ k P n ω| < η := by
      rw [hsplit]
      calc |S_tr ω + ∑ j ∈ Finset.range (k n), Y_tail n j ω -
            ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω|
          ≤ |S_tr ω + ∑ j ∈ Finset.range (k n), Y_tail n j ω| +
            |∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω| := abs_sub _ _
        _ ≤ |S_tr ω| + |∑ j ∈ Finset.range (k n), Y_tail n j ω| +
            |∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω| :=
            add_le_add_left (abs_add_le _ _) _
        _ = |S_tr ω| + ∑ j ∈ Finset.range (k n), Y_tail n j ω +
            ∑ j ∈ Finset.range (k n), ((P n)[Y_tail n j | ℱ n j]) ω := by
            rw [abs_of_nonneg hYt_nn, abs_of_nonneg hce_nn]
        _ < η / 3 + η / 3 + η / 3 := by linarith
        _ = η := by ring
    exact not_le_of_gt htri htarget
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans_lt hBad_lt

end LenglartAndQuadVar

end ProbabilityTheory
