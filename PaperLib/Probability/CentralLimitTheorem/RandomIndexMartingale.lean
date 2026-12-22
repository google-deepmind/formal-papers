module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg

import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Random-Index Weak Convergence for Square-Integrable and Predictable-QV Martingales

This module develops random-index weak convergence for square-integrable martingales and
predictable-quadratic-variation random-index weak convergence without global `L²` integrability,
built over `TauCeti`'s martingale `L²` increment orthogonality and Doob `L^p` maximal inequalities:

1. **Random-index weak convergence for square-integrable martingales**
   (Anscombe / Andral–Douc–Marival–Robert): transfers `M n / √n → Z` (for an arbitrary real limit
   random variable `Z`) across random indices `τ n / a n → lam > 0` in probability under linear
   second-moment growth `(∫ (M n)² ∂P) / n → σ_sq`.
2. **Predictable-quadratic-variation random-index martingale weak convergence**: replaces global
   `L²(P)` integrability of `M_n` with `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff` and
   predictable cumulative-variance stopping on short windows around `⌊a n * lam⌋₊`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex_of_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_randomIndex_mul_martingale_of_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_randomIndex_mul_martingale`: random-index weak
  convergence for square-integrable martingales under deterministic and random scales.
* `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff`,
  `ProbabilityTheory.isLocallySqIntegrableMartingaleDiff_zero`,
  `ProbabilityTheory.isLocallySqIntegrableMartingaleDiff_of_martingale`,
  `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff.measureReal_exists_le_abs_sum_ge_le`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff_of_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_martingaleDiff`:
  locally square-integrable martingale differences and predictable-quadratic-variation random-index
  weak convergence without global `𝔼[M_n²] < ∞`.

## References

* Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert, *The Importance Markov Chain*,
  arXiv:2207.08271 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma tendsto_natFloor_div_self {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ (⌊b n⌋₊ : ℝ) / b n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / ε))
  have hMε : 1 / ε < M := (le_max_right 1 (1 / ε)).trans_lt hM
  filter_upwards [hb.eventually (eventually_ge_atTop (M : ℝ))] with n hn
  have hb_pos : 0 < b n := lt_of_lt_of_le (by positivity)
    ((le_max_left 1 (1 / ε)).trans_lt hM |>.le.trans hn)
  have h1 : (⌊b n⌋₊ : ℝ) / b n ≤ 1 := (div_le_one hb_pos).mpr (Nat.floor_le hb_pos.le)
  have h2 : 1 - 1 / b n < (⌊b n⌋₊ : ℝ) / b n := by
    rw [sub_div' hb_pos.ne', one_mul]
    exact div_lt_div_of_pos_right (by linarith [Nat.lt_floor_add_one (b n)]) hb_pos
  have hinv : 1 / b n < ε :=
    (div_lt_iff₀ hb_pos).mpr (by linarith [(div_lt_iff₀ hε).mp (hMε.trans_le hn)])
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_measureReal_dist_ge_of_eventually_lt' {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι}
    {Y X : (i : ι) → Ω i → ℝ} {ε : ℝ}
    (h : ∀ᶠ i in l, ∀ ω, dist (Y i ω) (X i ω) < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) :=
  tendsto_const_nhds.congr' <| h.mono fun i hi ↦ by
    have hemp : {ω : Ω i | ε ≤ dist (Y i ω) (X i ω)} = ∅ := by ext ω; simp [not_le_of_gt (hi ω)]
    dsimp only; rw [hemp, measureReal_empty]

private lemma random_index_window_subset {Ω : Type*} {M : ℕ → Ω → ℝ}
    {τ : ℕ → Ω → ℕ} {a : ℕ → ℝ} {lam δ ε : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4)
    (hbn_pos : 0 < a n * lam) (hkn_pos : 0 < (⌊a n * lam⌋₊ : ℝ))
    (hkn_gt_δ : 2 / δ < (⌊a n * lam⌋₊ : ℝ)) :
    let k : ℕ := ⌊a n * lam⌋₊
    let r : ℕ := ⌊δ * (k : ℝ)⌋₊
    let m₀ : ℕ := k - r
    {ω | ε ≤ dist ((√(k : ℝ))⁻¹ * M (τ n ω) ω) ((√(k : ℝ))⁻¹ * M k ω)} ⊆
      {ω | δ * lam / 4 ≤ |(τ n ω : ℝ) / a n - lam|} ∪
        {ω | ∃ u ≤ 2 * r, (ε / 2) * √(k : ℝ) ≤ |M (m₀ + u) ω - M m₀ ω|} := by
  intro k r m₀ ω hω
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkn_pos
  have han_pos : 0 < a n := (mul_pos_iff_of_pos_right hlam).mp hbn_pos
  have hr_le_k : r ≤ k :=
    Nat.cast_le (α := ℝ).mp ((Nat.floor_le (by positivity)).trans (by nlinarith))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq, ← mul_sub, abs_mul,
    abs_inv, abs_of_pos hsqrt_pos] at hω ⊢
  have hM_ge : ε * √(k : ℝ) ≤ |M (τ n ω) ω - M k ω| := by
    linarith [(le_inv_mul_iff₀ hsqrt_pos).mp hω]
  rcases lt_or_ge (δ * (k : ℝ)) |(τ n ω : ℝ) - (k : ℝ)| with h_idx_far | h_idx_near
  · refine Or.inl (by_contra fun h_close ↦ ?_)
    have h_close' : |(τ n ω : ℝ) / a n - lam| < δ * lam / 4 := lt_of_not_ge h_close
    have hdiff_id : (τ n ω : ℝ) - (k : ℝ) =
        a n * ((τ n ω : ℝ) / a n - lam) + (a n * lam - (k : ℝ)) := by
      field_simp [han_pos.ne']; ring
    have hfl_diff : |a n * lam - (k : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hbn_pos.le))]
      linarith [Nat.lt_floor_add_one (a n * lam)]
    have han_le : a n ≤ (2 / lam) * (k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero fun hk0 ↦ by
          have : (k : ℝ) = 0 := by exact_mod_cast hk0
          linarith)
      linarith [Nat.lt_floor_add_one (a n * lam)]
    have h1_lt : 1 < (δ / 2) * (k : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hkn_gt_δ]
    have htri : |(τ n ω : ℝ) - (k : ℝ)| ≤
        a n * |(τ n ω : ℝ) / a n - lam| + |a n * lam - (k : ℝ)| :=
      hdiff_id ▸ (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos han_pos])
    have hmul1 : a n * |(τ n ω : ℝ) / a n - lam| ≤ ((2 / lam) * (k : ℝ)) * (δ * lam / 4) :=
      mul_le_mul han_le h_close'.le (abs_nonneg _) (by positivity)
    linarith [show ((2 / lam) * (k : ℝ)) * (δ * lam / 4) = (δ / 2) * (k : ℝ) by
      field_simp [hlam.ne']; ring]
  · refine Or.inr ?_
    let j : ℕ := τ n ω
    have hj_bounds : m₀ ≤ j ∧ j ≤ m₀ + 2 * r := by
      rcases lt_or_ge j k with hlt | hge
      · have hsub_le : k - j ≤ r := Nat.le_floor <| (Nat.cast_sub hlt.le).trans_le <|
          (le_abs_self _).trans (abs_sub_comm (j : ℝ) (k : ℝ) ▸ h_idx_near)
        exact ⟨by omega, by omega⟩
      · have hsub_le : j - k ≤ r := Nat.le_floor <|
          (Nat.cast_sub hge).trans_le ((le_abs_self _).trans h_idx_near)
        exact ⟨by omega, by omega⟩
    have htri : |M j ω - M k ω| ≤
        |M (m₀ + (j - m₀)) ω - M m₀ ω| + |M (m₀ + r) ω - M m₀ ω| := by
      rw [show m₀ + (j - m₀) = j by omega, show m₀ + r = k by omega,
        show M j ω - M k ω = (M j ω - M m₀ ω) - (M k ω - M m₀ ω) by ring]
      exact abs_sub _ _
    by_contra! hall; linarith [hall (j - m₀) (by omega), hall r (by omega)]

private lemma tendstoInDistribution_inv_sqrt_mul_of_stopped_natFloor_diff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} {lam : ℝ}
    (hM_aem : ∀ m, AEMeasurable (M m) P)
    (hMZ : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * M m ω) atTop Z (fun _ ↦ P) P')
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ dist
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * M (τ n ω) ω)
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * M ⌊a n * lam⌋₊ ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(a n * lam))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' := by
  let b : ℕ → ℝ := fun n ↦ a n * lam
  have hb : Tendsto b atTop atTop := ha.atTop_mul_const hlam
  let k : ℕ → ℕ := fun n ↦ ⌊b n⌋₊
  have hM_stop_aem (n : ℕ) : AEMeasurable (fun ω ↦ M (τ n ω) ω) P :=
    aemeasurable_eval_randomIndex hM_aem (hτ n)
  have hMZ_k : TendstoInDistribution (fun n ω ↦ (√(k n : ℝ))⁻¹ * M (k n) ω) atTop Z
      (fun _ ↦ P) P' :=
    ⟨fun n ↦ hMZ.forall_aemeasurable (k n), hMZ.aemeasurable_limit,
      hMZ.tendsto.comp (tendsto_nat_floor_atTop.comp hb)⟩
  have hstopped_k : TendstoInDistribution (fun n ω ↦ (√(k n : ℝ))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hMZ_k
      (fun n ↦ (hM_stop_aem n).const_mul _) hdiff
  let w : ℕ → ℝ := fun n ↦ √((k n : ℝ) / b n)
  have hw_lim : Tendsto w atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_natFloor_div_self hb)
  have hscaled : TendstoInDistribution
      (fun n ω ↦ w n * ((√(k n : ℝ))⁻¹ * M (τ n ω) ω)) atTop Z (fun _ ↦ P) P' := by
    simpa only [one_mul] using hstopped_k.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun n (_ : Ω) ↦ w n) (c := (1 : ℝ)) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) fun ε hε ↦
        tendsto_measureReal_dist_ge_of_eventually_lt' <|
          (hw_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono fun _ hn _ ↦ hn
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hscaled
    (fun n ↦ (hM_stop_aem n).const_mul _) fun ε _ ↦
      tendsto_measureReal_dist_ge_of_eventually_lt' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hbn ω
  have h1k : 1 ≤ k n := Nat.le_floor (by exact_mod_cast hbn : ((1 : ℕ) : ℝ) ≤ b n)
  have hkn_pos : 0 < (k n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpt : (√(b n))⁻¹ * M (τ n ω) ω = w n * ((√(k n : ℝ))⁻¹ * M (τ n ω) ω) := by
    dsimp [w]; rw [Real.sqrt_div hkn_pos.le, div_mul_eq_mul_div,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hkn_pos).ne', div_eq_inv_mul]
  rwa [hpt, dist_self]

private lemma tendstoInDistribution_inv_sqrt_randomIndex_of_det_scale
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} {lam : ℝ}
    (hM_aem : ∀ m, AEMeasurable (M m) P)
    (hdet : TendstoInDistribution (fun n ω ↦ (√(a n * lam))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P')
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun n ω ↦ (√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' := by
  let s : ℕ → Ω → ℝ := fun n ω ↦ √((τ n ω : ℝ) / (a n * lam))
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hs_aem (n : ℕ) : AEMeasurable (s n) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((hcast_meas.comp_aemeasurable (hτ n)).div_const (a n * lam))
  have hs_lim (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_sqrt.continuousAt (x := 1)) ε hε
    have hreal : Tendsto (fun n ↦ P.real {ω | δ * lam / 2 ≤ |(τ n ω : ℝ) / a n - lam|})
        atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp hτa) (δ * lam / 2) (by positivity))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hreal
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
    have hdiv : |(τ n ω : ℝ) / (a n * lam) - 1| < δ := by
      have h_id : (τ n ω : ℝ) / (a n * lam) - 1 = lam⁻¹ * ((τ n ω : ℝ) / a n - lam) := by
        rw [div_mul_eq_div_div]; field_simp [hlam.ne']
      rw [h_id, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
      linarith [mul_lt_mul_of_pos_left hlt (inv_pos.mpr hlam),
        show lam⁻¹ * (δ * lam / 2) = δ / 2 by field_simp [hlam.ne']]
    have hsqrt_lt := hδ hdiv; rw [Real.dist_eq, Real.sqrt_one] at hsqrt_lt
    exact not_lt_of_ge hω hsqrt_lt
  have hdiv : TendstoInDistribution
      (fun n ω ↦ ((√(a n * lam))⁻¹ * M (τ n ω) ω) / s n ω) atTop Z (fun _ ↦ P) P' := by
    simpa only [div_one] using hdet.div_of_tendsto_measure_abs_sub_ge one_ne_zero hs_aem hs_lim
  have hM_stop_aem (n : ℕ) : AEMeasurable (fun ω ↦ (√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω) P :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (hcast_meas.comp_aemeasurable (hτ n))).inv).mul (aemeasurable_eval_randomIndex hM_aem (hτ n))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv hM_stop_aem fun ε _ ↦
    tendsto_measureReal_dist_ge_of_eventually_lt' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n han ω
  have hsqrt_ne : √(a n * lam) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos han hlam)).ne'
  have hpt : (√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω =
      ((√(a n * lam))⁻¹ * M (τ n ω) ω) / s n ω := by
    rcases eq_or_ne (τ n ω) 0 with h0 | hne
    · simp [s, h0]
    · dsimp [s]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; field_simp [hsqrt_ne]
  rwa [hpt, dist_self]

private lemma sum_indicator_prefix_le {v : ℕ → ℝ} {m : ℕ} {K : ℝ} (hK : 0 ≤ K)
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

private lemma natFloor_window_diff_le {k r : ℕ} {δ σ_sq c : ℝ} {f : ℕ → ℝ}
    (hc_pos : 0 < c) (hr_le_k : r ≤ k) (hr_le_δ : (r : ℝ) ≤ δ * (k : ℝ))
    (h1 : |f (k - r + 2 * r) - σ_sq| ≤ c) (h2 : |f (k - r) - σ_sq| ≤ c) :
    ((k - r + 2 * r : ℕ) : ℝ) * f (k - r + 2 * r) - ((k - r : ℕ) : ℝ) * f (k - r) ≤
      3 * (k : ℝ) * c + 2 * δ * (k : ℝ) * |σ_sq| := by
  have hm₂_eq : (k - r) + 2 * r = k + r := by omega
  have hm₀_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_k
  have hm₂_le : ((k - r + 2 * r : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    rw [hm₂_eq, Nat.cast_add]; linarith [show (r : ℝ) ≤ (k : ℝ) by exact_mod_cast hr_le_k]
  have hm₀_le : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hid : ((k - r + 2 * r : ℕ) : ℝ) * f (k - r + 2 * r) - ((k - r : ℕ) : ℝ) * f (k - r) =
      ((k - r + 2 * r : ℕ) : ℝ) * (f (k - r + 2 * r) - σ_sq) -
        ((k - r : ℕ) : ℝ) * (f (k - r) - σ_sq) + 2 * (r : ℝ) * σ_sq := by
    rw [hm₂_eq, Nat.cast_add, hm₀_cast]; ring
  have ht1 : ((k - r + 2 * r : ℕ) : ℝ) * (f (k - r + 2 * r) - σ_sq) ≤ 2 * (k : ℝ) * c :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm₂_le hc_pos.le)
  have ht2 : -(((k - r : ℕ) : ℝ) * (f (k - r) - σ_sq)) ≤ (k : ℝ) * c := by
    calc -(((k - r : ℕ) : ℝ) * (f (k - r) - σ_sq)) =
          ((k - r : ℕ) : ℝ) * -(f (k - r) - σ_sq) := by ring
      _ ≤ ((k - r : ℕ) : ℝ) * c :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h2) (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_right hm₀_le hc_pos.le
  have ht3 : 2 * (r : ℝ) * σ_sq ≤ 2 * δ * (k : ℝ) * |σ_sq| := by
    calc 2 * (r : ℝ) * σ_sq ≤ 2 * (r : ℝ) * |σ_sq| :=
          mul_le_mul_of_nonneg_left (le_abs_self σ_sq) (by positivity)
      _ ≤ 2 * (δ * (k : ℝ)) * |σ_sq| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = 2 * δ * (k : ℝ) * |σ_sq| := by ring
  linarith

private lemma eventually_natFloor_window_bounds {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4) (M₁ : ℕ) :
    ∀ᶠ n in atTop, 0 < b n ∧ 0 < (⌊b n⌋₊ : ℝ) ∧ 2 / δ < (⌊b n⌋₊ : ℝ) ∧
      ⌊δ * (⌊b n⌋₊ : ℝ)⌋₊ ≤ ⌊b n⌋₊ ∧ M₁ ≤ ⌊b n⌋₊ - ⌊δ * (⌊b n⌋₊ : ℝ)⌋₊ ∧
      0 < ((⌊b n⌋₊ - ⌊δ * (⌊b n⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) ∧
      0 < ((⌊b n⌋₊ - ⌊δ * (⌊b n⌋₊ : ℝ)⌋₊ + 2 * ⌊δ * (⌊b n⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max 4 (2 / δ)) (2 * ((M₁ : ℝ) + 1)))
  filter_upwards [hb.eventually (eventually_ge_atTop ((M₀ : ℝ) + 1))] with n hbn
  have hM₀_ge4 : (4 : ℝ) ≤ M₀ := ((le_max_left 4 (2 / δ)).trans (le_max_left _ _)).trans hM₀.le
  let k : ℕ := ⌊b n⌋₊
  have hkR_ge : (M₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_floor (by linarith : (M₀ : ℝ) ≤ b n)
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk_gt_δ : 2 / δ < (k : ℝ) :=
    (((le_max_right 4 (2 / δ)).trans (le_max_left _ _)).trans_lt hM₀).trans_le hkR_ge
  let r : ℕ := ⌊δ * (k : ℝ)⌋₊
  have hr_le_q : (r : ℝ) ≤ (k : ℝ) / 4 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hr_le_k : r ≤ k := Nat.cast_le (α := ℝ).mp (hr_le_q.trans (by linarith))
  have hm₀R_gt : (M₁ : ℝ) + 1 < ((k - r : ℕ) : ℝ) := by
    have := ((le_max_right _ _).trans_lt hM₀).trans_le hkR_ge
    linarith [Nat.cast_sub (R := ℝ) hr_le_k]
  have hm₀_pos : 0 < ((k - r : ℕ) : ℝ) := by linarith
  have hm₀_pos_nat : 0 < k - r := by exact_mod_cast hm₀_pos
  exact ⟨by linarith, hk_pos, hk_gt_δ, hr_le_k,
    Nat.cast_le (α := ℝ).mp (by linarith : (M₁ : ℝ) ≤ ((k - r : ℕ) : ℝ)), hm₀_pos,
    by exact_mod_cast (show 0 < k - r + 2 * r by omega)⟩

private lemma measureReal_exists_le_abs_ge_le_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (N : ℕ) (hLp : MemLp (M N) 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k ≤ N, ε ≤ |M k ω|} ≤ ε⁻¹ ^ 2 * ∫ ω, (M N ω) ^ 2 ∂P := by
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hmax := hM.submartingale_norm.rpow_mul_measure_exists_mem_le_le_setIntegral
    ε₀ (F := Finset.Iic N) (T := N) (fun _ ht ↦ Finset.mem_Iic.mp ht)
    (.of_forall fun _ ↦ norm_nonneg _) (p := 2) (by norm_num)
    (by simpa [ENNReal.ofReal_ofNat] using hLp.norm)
  have hset : {ω | ∃ k ∈ Finset.Iic N, (ε₀ : ℝ) ≤ ‖M k ω‖} =
      {ω | ∃ k ≤ N, ε ≤ |M k ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_Iic, Real.norm_eq_abs]; rfl
  have hsq : ∀ ω, ‖M N ω‖ ^ (2 : ℝ) = (M N ω) ^ 2 := fun ω ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [hset, hsq] at hmax
  have hint_le :
      (∫ ω in {ω | ∃ k ≤ N, ε ≤ |M k ω|}, (M N ω) ^ 2 ∂P) ≤ ∫ ω, (M N ω) ^ 2 ∂P :=
    setIntegral_le_integral hLp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  have hbound : (ε₀ : ℝ≥0∞) ^ (2 : ℝ) * P {ω | ∃ k ≤ N, ε ≤ |M k ω|} ≤
      ENNReal.ofReal (∫ ω, (M N ω) ^ 2 ∂P) :=
    hmax.trans (ENNReal.ofReal_le_ofReal hint_le)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, Real.rpow_two,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
  change ε ^ 2 * P.real {ω | ∃ k ≤ N, ε ≤ |M k ω|} ≤ ∫ ω, (M N ω) ^ 2 ∂P at htoReal
  rw [inv_pow]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr htoReal

end Helpers

/-! ### Random-Index Weak Convergence for Square-Integrable Martingales -/

section RandomIndexSqIntegrable

private lemma tendsto_measureReal_stopped_martingale_natFloor_diff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P)
    (hsq : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 σ_sq))
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * M (τ n ω) ω)
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * M ⌊a n * lam⌋₊ ω)}) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ a n * lam
  have hb : Tendsto b atTop atTop := ha.atTop_mul_const hlam
  let k : ℕ → ℕ := fun n ↦ ⌊b n⌋₊
  let D : ℕ → ℝ := fun m ↦ (∫ ω, (M m ω) ^ 2 ∂P) / (m : ℝ)
  rw [Metric.tendsto_nhds]; intro η hη
  let δ : ℝ := min (1 / 4) (η * ε ^ 2 / (48 * (|σ_sq| + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_bound : 12 * (|σ_sq| + 1) * δ / ε ^ 2 ≤ η / 4 := by
    have h1 : 12 * (|σ_sq| + 1) * δ ≤ 12 * (|σ_sq| + 1) * (η * ε ^ 2 / (48 * (|σ_sq| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : 12 * (|σ_sq| + 1) * (η * ε ^ 2 / (48 * (|σ_sq| + 1))) = η * ε ^ 2 / 4 := by
      field_simp [show |σ_sq| + 1 ≠ 0 by positivity]; ring
    rw [div_le_iff₀ (sq_pos_of_pos hε)]; linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hsq.eventually (Metric.ball_mem_nhds σ_sq hδ_pos))
  have hτ_prob : Tendsto (fun n ↦ P.real {ω | δ * lam / 4 ≤ |(τ n ω : ℝ) / a n - lam|})
      atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp hτa) (δ * lam / 4) (by positivity))
  filter_upwards [eventually_natFloor_window_bounds hb hδ_pos hδ_le_q M₁,
    hτ_prob.eventually (gt_mem_nhds (by positivity : 0 < η / 4))] with n hwin hτ_small
  obtain ⟨hbn_pos, hkn_pos, hkn_gt_δ, hr_le_kn, hm₀_ge_M₁, hm₀_pos, hm₂_pos⟩ := hwin
  let r : ℕ := ⌊δ * (k n : ℝ)⌋₊
  let m₀ : ℕ := k n - r
  let hshift : Monotone (fun u ↦ m₀ + u) := fun _ _ huv ↦ Nat.add_le_add_left huv m₀
  let 𝒢 : Filtration ℕ mΩ := ℱ.comp hshift
  let Y : ℕ → Ω → ℝ := fun u ↦ M (m₀ + u) - M m₀
  have hY_mg : Martingale Y 𝒢 P :=
    (hM.comp hshift).sub (martingale_const_fun 𝒢 P
      (by simpa [𝒢] using hM.stronglyMeasurable m₀) (hM.integrable m₀))
  have hdoob : P.real {ω | ∃ u ≤ 2 * r, (ε / 2) * √(k n : ℝ) ≤ |Y u ω|} ≤ η / 4 := by
    have h1 := measureReal_exists_le_abs_ge_le_of_martingale hY_mg (2 * r)
      ((hLp (m₀ + 2 * r)).sub (hLp m₀)) (ε := (ε / 2) * √(k n : ℝ)) (by positivity)
    have horth : ∫ ω, (M (m₀ + 2 * r) ω - M m₀ ω) ^ 2 ∂P =
        ∫ ω, (M (m₀ + 2 * r) ω) ^ 2 ∂P - ∫ ω, (M m₀ ω) ^ 2 ∂P := by
      simpa only [Measure.restrict_univ,
        integral_sub (hLp (m₀ + 2 * r)).integrable_sq (hLp m₀).integrable_sq] using
        hM.setIntegral_sub_sq (Nat.le_add_right m₀ (2 * r)) (hLp (m₀ + 2 * r)) MeasurableSet.univ
    have hD0 : ∫ ω, (M m₀ ω) ^ 2 ∂P = (m₀ : ℝ) * D m₀ := by
      dsimp only [D]; rw [mul_div_cancel₀ _ hm₀_pos.ne']
    have hD2 : ∫ ω, (M (m₀ + 2 * r) ω) ^ 2 ∂P = ((m₀ + 2 * r : ℕ) : ℝ) * D (m₀ + 2 * r) := by
      dsimp only [D]; rw [mul_div_cancel₀ _ hm₂_pos.ne']
    have hw : ((m₀ + 2 * r : ℕ) : ℝ) * D (m₀ + 2 * r) - (m₀ : ℝ) * D m₀ ≤
        3 * (k n : ℝ) * δ + 2 * δ * (k n : ℝ) * |σ_sq| := by
      dsimp only [m₀, r, k]
      exact natFloor_window_diff_le (f := D) hδ_pos hr_le_kn (Nat.floor_le (by positivity))
        (by simpa only [Real.dist_eq] using
          (hM₁ (m₀ + 2 * r) (hm₀_ge_M₁.trans (Nat.le_add_right _ _))).le)
        (by simpa only [Real.dist_eq] using (hM₁ m₀ hm₀_ge_M₁).le)
    have hdiff_le : ∫ ω, (M (m₀ + 2 * r) ω) ^ 2 ∂P - ∫ ω, (M m₀ ω) ^ 2 ∂P ≤
        3 * (|σ_sq| + 1) * δ * (k n : ℝ) := by
      have hk1 : 3 * (k n : ℝ) * δ + 2 * δ * (k n : ℝ) * |σ_sq| ≤
          3 * (|σ_sq| + 1) * δ * (k n : ℝ) := by
        have h_nn : 0 ≤ δ * (k n : ℝ) * |σ_sq| := by positivity
        linarith
      rw [hD2, hD0]; linarith
    refine h1.trans ?_
    change ((ε / 2 * √(k n : ℝ))⁻¹ ^ 2 * ∫ ω, (M (m₀ + 2 * r) ω - M m₀ ω) ^ 2 ∂P) ≤ η / 4
    rw [horth, inv_pow, mul_pow, Real.sq_sqrt hkn_pos.le]
    refine ((mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq ?_).trans hδ_bound
    field_simp [hε.ne', hkn_pos.ne']; ring
  have hsub := random_index_window_subset (M := M) (τ := τ) hlam hδ_pos hδ_le_q hbn_pos
    hkn_pos hkn_gt_δ (ε := ε)
  have htot : P.real
      {ω | ε ≤ dist ((√(k n : ℝ))⁻¹ * M (τ n ω) ω) ((√(k n : ℝ))⁻¹ * M (k n) ω)} ≤
        η / 4 + η / 4 :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (le_of_lt hτ_small) hdoob))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact htot.trans_lt (by linarith)

/-- **Random-index weak convergence for square-integrable martingales (general deterministic
scale)**: let `M` be a real square-integrable `ℱ`-martingale on a probability space `(Ω, P)` such
that `M n / √n → Z` in distribution (for an arbitrary real limit random variable `Z`) and
`(∫ (M n)² ∂P) / n → σ_sq`. For any sequence `a n → +∞`, `lam > 0`, and `P`-a.e. measurable random
indices `τ n` satisfying `τ n / a n → lam` in `P`-measure, `(√(a n * lam))⁻¹ * M (τ n ω) ω`
converges in distribution to `Z`. -/
theorem tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex_of_tendsto
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ}
    {σ_sq lam : ℝ} (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P)
    (hMZ : TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop Z (fun _ ↦ P) P')
    (hsq : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 σ_sq))
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(a n * lam))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_mul_of_stopped_natFloor_diff
    (fun m ↦ (hLp m).aemeasurable) (by simpa only [inv_mul_eq_div] using hMZ) ha hlam hτ
    fun _ hε ↦ tendsto_measureReal_stopped_martingale_natFloor_diff hM hLp hsq ha hlam hτa hε

/-- **Random-index weak convergence for square-integrable martingales**: if `M` is a real
square-integrable `ℱ`-martingale on a probability space `(Ω, P)` satisfying `M n / √n → Z` in
distribution and `(∫ (M n)² ∂P) / n → σ_sq`, and `τ n : Ω → ℕ` are `P`-a.e. measurable random
indices with `τ n / n → lam > 0` in `P`-measure, then `(√(n * lam))⁻¹ * M (τ n ω) ω → Z` in
distribution. -/
theorem tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P)
    (hMZ : TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop Z (fun _ ↦ P) P')
    (hsq : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 σ_sq))
    (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτ_prob : TendstoInMeasure P (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√((n : ℝ) * lam))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex_of_tendsto
    hM hLp hMZ hsq tendsto_natCast_atTop_atTop hlam hτ hτ_prob

/-- **Randomly normalized weak convergence for square-integrable martingales (general scale)**:
under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex_of_tendsto`,
`(√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_randomIndex_mul_martingale_of_tendsto
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ}
    {σ_sq lam : ℝ} (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P)
    (hMZ : TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop Z (fun _ ↦ P) P')
    (hsq : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 σ_sq))
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_randomIndex_of_det_scale (fun m ↦ (hLp m).aemeasurable)
    (tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex_of_tendsto
      hM hLp hMZ hsq ha hlam hτ hτa)
    ha hlam hτ hτa

/-- **Randomly normalized weak convergence for square-integrable martingales**: under the
hypotheses of `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex`,
`(√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_randomIndex_mul_martingale
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P)
    (hMZ : TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop Z (fun _ ↦ P) P')
    (hsq : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 σ_sq))
    (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτ_prob : TendstoInMeasure P (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(τ n ω : ℝ))⁻¹ * M (τ n ω) ω) atTop Z
      (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_randomIndex_mul_martingale_of_tendsto
    hM hLp hMZ hsq tendsto_natCast_atTop_atTop hlam hτ hτ_prob

end RandomIndexSqIntegrable

/-! ### Predictable-Quadratic-Variation Random-Index Martingale Weak Convergence -/

section LocallySqIntegrableMartingaleDiff

/-- A sequence of adapted real increments `d : ℕ → Ω → ℝ` together with nonnegative predictable
conditional variances `v : ℕ → Ω → ℝ` is a **locally square-integrable martingale difference
sequence** (`IsLocallySqIntegrableMartingaleDiff d v ℱ P`) if each `d j` is strongly
`ℱ (j + 1)`-measurable, each `v j` is strongly `ℱ j`-measurable and nonnegative everywhere, and
whenever `v j` is bounded above by `B` on an `ℱ j`-measurable event `G`, the localized increment
`G.indicator (d j)` belongs to `L²(P)` with `P[G.indicator (d j) | ℱ j] =ᵐ[P] 0` and
`P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j)`. -/
@[expose] def IsLocallySqIntegrableMartingaleDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (d v : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop :=
  (∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)) ∧
  (∀ j, StronglyMeasurable[ℱ j] (v j)) ∧
  (∀ j ω, 0 ≤ v j ω) ∧
  ∀ (j : ℕ) (G : Set Ω) (B : ℝ), MeasurableSet[ℱ j] G → (∀ ω ∈ G, v j ω ≤ B) →
    MemLp (G.indicator (d j)) 2 P ∧
    P[G.indicator (d j) | ℱ j] =ᵐ[P] 0 ∧
    P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j)

/-- Definitional unfolding of `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff`. -/
theorem isLocallySqIntegrableMartingaleDiff_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (d v : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsLocallySqIntegrableMartingaleDiff d v ℱ P =
      ((∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)) ∧
      (∀ j, StronglyMeasurable[ℱ j] (v j)) ∧
      (∀ j ω, 0 ≤ v j ω) ∧
      ∀ (j : ℕ) (G : Set Ω) (B : ℝ), MeasurableSet[ℱ j] G → (∀ ω ∈ G, v j ω ≤ B) →
        MemLp (G.indicator (d j)) 2 P ∧
        P[G.indicator (d j) | ℱ j] =ᵐ[P] 0 ∧
        P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j)) := rfl

/-- Equivalence characterization of `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff`. -/
@[simp, grind =]
theorem isLocallySqIntegrableMartingaleDiff_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d v : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} :
    IsLocallySqIntegrableMartingaleDiff d v ℱ P ↔
      (∀ j, StronglyMeasurable[ℱ (j + 1)] (d j)) ∧
      (∀ j, StronglyMeasurable[ℱ j] (v j)) ∧
      (∀ j ω, 0 ≤ v j ω) ∧
      ∀ (j : ℕ) (G : Set Ω) (B : ℝ), MeasurableSet[ℱ j] G → (∀ ω ∈ G, v j ω ≤ B) →
        MemLp (G.indicator (d j)) 2 P ∧
        P[G.indicator (d j) | ℱ j] =ᵐ[P] 0 ∧
        P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j) := Iff.rfl

section Projections

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d v : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω}

/-- Each increment `d j` is strongly `ℱ (j + 1)`-measurable. -/
theorem IsLocallySqIntegrableMartingaleDiff.stronglyMeasurable_diff
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) (j : ℕ) :
    StronglyMeasurable[ℱ (j + 1)] (d j) := h.1 j

/-- Each predictable conditional variance `v j` is strongly `ℱ j`-measurable. -/
theorem IsLocallySqIntegrableMartingaleDiff.stronglyMeasurable_var
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) (j : ℕ) :
    StronglyMeasurable[ℱ j] (v j) := h.2.1 j

/-- Each predictable conditional variance `v j` is nonnegative everywhere. -/
theorem IsLocallySqIntegrableMartingaleDiff.var_nonneg
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) (j : ℕ) (ω : Ω) :
    0 ≤ v j ω := h.2.2.1 j ω

/-- On any `ℱ j`-measurable event `G` where `v j ≤ B`, `G.indicator (d j) ∈ L²(P)`. -/
theorem IsLocallySqIntegrableMartingaleDiff.memLp_indicator
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) {j : ℕ} {G : Set Ω} {B : ℝ}
    (hG : MeasurableSet[ℱ j] G) (hB : ∀ ω ∈ G, v j ω ≤ B) :
    MemLp (G.indicator (d j)) 2 P := (h.2.2.2 j G B hG hB).1

/-- On any `ℱ j`-measurable event `G` where `v j ≤ B`, `P[G.indicator (d j) | ℱ j] =ᵐ[P] 0`. -/
theorem IsLocallySqIntegrableMartingaleDiff.condExp_indicator_ae_eq_zero
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) {j : ℕ} {G : Set Ω} {B : ℝ}
    (hG : MeasurableSet[ℱ j] G) (hB : ∀ ω ∈ G, v j ω ≤ B) :
    P[G.indicator (d j) | ℱ j] =ᵐ[P] 0 := (h.2.2.2 j G B hG hB).2.1

/-- On any `ℱ j`-measurable event `G` where `v j ≤ B`,
`P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j)`. -/
theorem IsLocallySqIntegrableMartingaleDiff.condExp_indicator_sq_ae_eq
    (h : IsLocallySqIntegrableMartingaleDiff d v ℱ P) {j : ℕ} {G : Set Ω} {B : ℝ}
    (hG : MeasurableSet[ℱ j] G) (hB : ∀ ω ∈ G, v j ω ≤ B) :
    P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j) :=
  (h.2.2.2 j G B hG hB).2.2

end Projections

/-- The identically zero pair `(0, 0)` satisfies `IsLocallySqIntegrableMartingaleDiff`. -/
theorem isLocallySqIntegrableMartingaleDiff_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsLocallySqIntegrableMartingaleDiff (fun _ _ ↦ 0) (fun _ _ ↦ 0) ℱ P := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ le_rfl,
    fun j G _ _ _ ↦ ?_⟩
  have h0 : G.indicator (fun _ : Ω ↦ (0 : ℝ)) = 0 := by ext; simp
  have h0_sq : (fun ω : Ω ↦ (0 : Ω → ℝ) ω ^ 2) = 0 := by ext; simp
  rw [h0, h0_sq]
  exact ⟨MemLp.zero, by rw [condExp_zero], by rw [condExp_zero]⟩

/-- **Bridge from global square-integrable martingales**: for any square-integrable martingale
`M : ℕ → Ω → ℝ` on a finite measure space `P`, the increments `d j ω := M (j + 1) ω - M j ω` and
canonical nonnegative conditional variances
`v j ω := max 0 (P[fun ω' ↦ (M (j + 1) ω' - M j ω') ^ 2 | ℱ j] ω)` satisfy
`IsLocallySqIntegrableMartingaleDiff d v ℱ P`. -/
theorem isLocallySqIntegrableMartingaleDiff_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ P) (hLp : ∀ n, MemLp (M n) 2 P) :
    IsLocallySqIntegrableMartingaleDiff
      (fun j ω ↦ M (j + 1) ω - M j ω)
      (fun j ω ↦ max 0 (P[fun ω' ↦ (M (j + 1) ω' - M j ω') ^ 2 | ℱ j] ω)) ℱ P := by
  let d : ℕ → Ω → ℝ := fun j ↦ M (j + 1) - M j
  let v : ℕ → Ω → ℝ := fun j ω ↦ max 0 (P[fun ω' ↦ (d j ω') ^ 2 | ℱ j] ω)
  refine ⟨fun j ↦ (hM.stronglyMeasurable (j + 1)).sub
      ((hM.stronglyMeasurable j).mono (ℱ.mono (Nat.le_succ j))),
    fun j ↦ (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp,
    fun _ _ ↦ le_max_left _ _, fun j G _ hG _ ↦ ?_⟩
  have hd_mem : MemLp (d j) 2 P := (hLp (j + 1)).sub (hLp j)
  have hG_amb : MeasurableSet G := ℱ.le j _ hG
  have hind_mem : MemLp (G.indicator (d j)) 2 P :=
    hd_mem.mono (hd_mem.aestronglyMeasurable.indicator hG_amb)
      (.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
  have hd_cond : P[d j | ℱ j] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (ℱ j),
      hM.condExp_ae_eq (Nat.le_succ j)] with ω hs hc
    rw [condExp_of_stronglyMeasurable (ℱ.le j) (hM.stronglyMeasurable j) (hM.integrable j)] at hs
    simp only [d, Pi.sub_apply, Pi.zero_apply] at hs ⊢
    exact hs.trans (sub_eq_zero.mpr hc)
  have hind_cond : P[G.indicator (d j) | ℱ j] =ᵐ[P] 0 :=
    (condExp_indicator (hd_mem.integrable one_le_two) hG).trans
      (hd_cond.indicator.trans (.of_forall fun _ ↦ by simp))
  have hv_ae : P[fun ω' ↦ (d j ω') ^ 2 | ℱ j] =ᵐ[P] v j :=
    (condExp_nonneg (μ := P) (m := ℱ j) (.of_forall fun ω ↦ sq_nonneg (d j ω))).mono
      fun _ hω ↦ (max_eq_right hω).symm
  have hsq_eq : (fun ω ↦ (G.indicator (d j) ω) ^ 2) = G.indicator (fun ω ↦ (d j ω) ^ 2) := by
    ext ω; by_cases hω : ω ∈ G <;> simp [hω]
  refine ⟨hind_mem, hind_cond, ?_⟩
  change P[fun ω ↦ (G.indicator (d j) ω) ^ 2 | ℱ j] =ᵐ[P] G.indicator (v j)
  rw [hsq_eq]
  exact (condExp_indicator hd_mem.integrable_sq hG).trans hv_ae.indicator

/-- **Predictable-stopping Doob `L²` maximal inequality** for locally square-integrable martingale
differences: on a probability space `(Ω, P)`, for any starting index `m₀ : ℕ`, horizon `N : ℕ`,
cumulative-variance cap `K ≥ 0`, and threshold `ε > 0`, the joint event where
`∑ j ∈ Finset.Ico m₀ (m₀ + N), v j ω ≤ K` and `∃ u ≤ N, ε ≤ |∑ q ∈ Finset.range u, d (m₀ + q) ω|`
has probability at most `ε⁻¹ ^ 2 * K`. -/
theorem IsLocallySqIntegrableMartingaleDiff.measureReal_exists_le_abs_sum_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d v : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hdv : IsLocallySqIntegrableMartingaleDiff d v ℱ P) (m₀ N : ℕ) {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε) :
    P.real {ω | (∑ j ∈ Finset.Ico m₀ (m₀ + N), v j ω ≤ K) ∧
      ∃ u ≤ N, ε ≤ |∑ q ∈ Finset.range u, d (m₀ + q) ω|} ≤ ε⁻¹ ^ 2 * K := by
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun u ↦ ℱ (m₀ + u), fun _ _ huv ↦ ℱ.mono (Nat.add_le_add_left huv m₀),
      fun u ↦ ℱ.le (m₀ + u)⟩
  let G : ℕ → Set Ω := fun u ↦ {ω | ∑ j ∈ Finset.Ico m₀ (m₀ + u + 1), v j ω ≤ K}
  have hG_meas (u : ℕ) : MeasurableSet[ℱ (m₀ + u)] (G u) :=
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hdv.stronglyMeasurable_var j).mono
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2))).measurable measurableSet_Iic
  have hG_bdd (u : ℕ) : ∀ ω ∈ G u, v (m₀ + u) ω ≤ K := fun ω hω ↦
    (Finset.single_le_sum (fun j _ ↦ hdv.var_nonneg j ω)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans hω
  let ξ : ℕ → Ω → ℝ := fun u ↦ (G u).indicator (d (m₀ + u))
  have hξ_mem (u : ℕ) : MemLp (ξ u) 2 P := hdv.memLp_indicator (hG_meas u) (hG_bdd u)
  have hξ_cond (u : ℕ) : P[ξ u | 𝒢 u] =ᵐ[P] 0 :=
    hdv.condExp_indicator_ae_eq_zero (hG_meas u) (hG_bdd u)
  have hξ_sq (u : ℕ) : P[fun ω ↦ (ξ u ω) ^ 2 | 𝒢 u] =ᵐ[P] (G u).indicator (v (m₀ + u)) :=
    hdv.condExp_indicator_sq_ae_eq (hG_meas u) (hG_bdd u)
  have hξ_sm (u : ℕ) : StronglyMeasurable[𝒢 (u + 1)] (ξ u) := by
    have hd_sm : StronglyMeasurable[ℱ (m₀ + (u + 1))] (d (m₀ + u)) := by
      simpa only [Nat.add_assoc] using hdv.stronglyMeasurable_diff (m₀ + u)
    exact hd_sm.indicator ((ℱ.mono (by omega : m₀ + u ≤ m₀ + (u + 1))) _ (hG_meas u))
  let W : ℕ → Ω → ℝ := fun i ω ↦ ∑ u ∈ Finset.range i, ξ u ω
  have hW_mg : Martingale W 𝒢 P :=
    TauCeti.MeasureTheory.martingale_sum_range hξ_sm
      (fun u ↦ (hξ_mem u).integrable one_le_two) hξ_cond
  have hW_int_sq : ∫ ω, (W N ω) ^ 2 ∂P =
      ∑ u ∈ Finset.range N, ∫ ω, (G u).indicator (v (m₀ + u)) ω ∂P :=
    (TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero hξ_sm hξ_mem hξ_cond N).trans
      (Finset.sum_congr rfl fun u _ ↦ by
        rw [← integral_condExp (𝒢.le u), integral_congr_ae (hξ_sq u)])
  have hsum_int_le : ∫ ω, (W N ω) ^ 2 ∂P ≤ K := by
    rw [hW_int_sq, ← integral_finsetSum _ fun u _ ↦ integrable_condExp.congr (hξ_sq u)]
    refine (integral_mono_ae
      (integrable_finsetSum _ fun u _ ↦ integrable_condExp.congr (hξ_sq u))
      (integrable_const K) (.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    have hpt (u : ℕ) : (G u).indicator (v (m₀ + u)) ω =
        (if ∑ r ∈ Finset.range (u + 1), v (m₀ + r) ω ≤ K then (1 : ℝ) else 0) *
          v (m₀ + u) ω := by
      have hIco : ∑ j ∈ Finset.Ico m₀ (m₀ + u + 1), v j ω =
          ∑ r ∈ Finset.range (u + 1), v (m₀ + r) ω := by
        rw [Finset.sum_Ico_eq_sum_range, show m₀ + u + 1 - m₀ = u + 1 by omega]
      dsimp only [G]
      by_cases h : ∑ j ∈ Finset.Ico m₀ (m₀ + u + 1), v j ω ≤ K <;>
        [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;>
        (rw [hIco] at h; simp [h])
    simp_rw [hpt]
    exact sum_indicator_prefix_le hK fun u _ ↦ hdv.var_nonneg (m₀ + u) ω
  have hsub_ev : {ω | (∑ j ∈ Finset.Ico m₀ (m₀ + N), v j ω ≤ K) ∧
      ∃ u ≤ N, ε ≤ |∑ q ∈ Finset.range u, d (m₀ + q) ω|} ⊆
      {ω | ∃ u ≤ N, ε ≤ |W u ω|} := by
    rintro ω ⟨htot, u, huN, hεu⟩
    refine ⟨u, huN, ?_⟩
    have hWq : W u ω = ∑ q ∈ Finset.range u, d (m₀ + q) ω :=
      Finset.sum_congr rfl fun q hq ↦ Set.indicator_of_mem
        ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (by have := Finset.mem_range.mp hq; omega))
          fun j _ _ ↦ hdv.var_nonneg j ω).trans htot) _
    rwa [hWq]
  exact (measureReal_mono hsub_ev).trans <|
    (measureReal_exists_le_abs_ge_le_of_martingale hW_mg N
      (memLp_finsetSum _ fun u _ ↦ hξ_mem u) hε).trans
      (mul_le_mul_of_nonneg_left hsum_int_le (by positivity))

private lemma tendsto_measureReal_stopped_martingaleDiff_natFloor_diff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hdv : IsLocallySqIntegrableMartingaleDiff d v ℱ P)
    (hv_prob : TendstoInMeasure P (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω)
      atTop (fun _ ↦ σ_sq))
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω)
      ((√(⌊a n * lam⌋₊ : ℝ))⁻¹ * ∑ j ∈ Finset.range ⌊a n * lam⌋₊, d j ω)}) atTop (𝓝 0) := by
  let M : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, d j ω
  let V : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, v j ω
  let b : ℕ → ℝ := fun n ↦ a n * lam
  have hb : Tendsto b atTop atTop := ha.atTop_mul_const hlam
  let k : ℕ → ℕ := fun n ↦ ⌊b n⌋₊
  rw [Metric.tendsto_nhds]; intro η hη
  let δ : ℝ := min (1 / 4) (η * ε ^ 2 / (32 * (|σ_sq| + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_bound : 8 * (|σ_sq| + 1) * δ / ε ^ 2 ≤ η / 4 := by
    have h1 : 8 * (|σ_sq| + 1) * δ ≤ 8 * (|σ_sq| + 1) * (η * ε ^ 2 / (32 * (|σ_sq| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : 8 * (|σ_sq| + 1) * (η * ε ^ 2 / (32 * (|σ_sq| + 1))) = η * ε ^ 2 / 4 := by
      field_simp [show |σ_sq| + 1 ≠ 0 by positivity]; ring
    rw [div_le_iff₀ (sq_pos_of_pos hε)]; linarith
  have hv_tail : Tendsto (fun m : ℕ ↦ P.real {ω | δ / 4 ≤ |(m : ℝ)⁻¹ * V m ω - σ_sq|})
      atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp hv_prob) (δ / 4) (by positivity))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hv_tail.eventually (gt_mem_nhds (by positivity : 0 < η / 8)))
  have hτ_prob : Tendsto (fun n ↦ P.real {ω | δ * lam / 4 ≤ |(τ n ω : ℝ) / a n - lam|})
      atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp hτa) (δ * lam / 4) (by positivity))
  filter_upwards [eventually_natFloor_window_bounds hb hδ_pos hδ_le_q M₁,
    hτ_prob.eventually (gt_mem_nhds (by positivity : 0 < η / 4))] with n hwin hτ_small
  obtain ⟨hbn_pos, hkn_pos, hkn_gt_δ, hr_le_kn, hm₀_ge_M₁, hm₀_pos, hm₂_pos⟩ := hwin
  let r : ℕ := ⌊δ * (k n : ℝ)⌋₊
  let m₀ : ℕ := k n - r
  let K : ℝ := 2 * (|σ_sq| + 1) * δ * (k n : ℝ)
  have hIco_sub : {ω | K < ∑ j ∈ Finset.Ico m₀ (m₀ + 2 * r), v j ω} ⊆
      {ω | δ / 4 ≤ |((m₀ + 2 * r : ℕ) : ℝ)⁻¹ * V (m₀ + 2 * r) ω - σ_sq|} ∪
        {ω | δ / 4 ≤ |(m₀ : ℝ)⁻¹ * V m₀ ω - σ_sq|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have hV_diff : ∑ j ∈ Finset.Ico m₀ (m₀ + 2 * r), v j ω = V (m₀ + 2 * r) ω - V m₀ ω := by
      have hadd := Finset.sum_range_add_sum_Ico (fun j ↦ v j ω) (Nat.le_add_right m₀ (2 * r))
      dsimp only [V]; linarith
    have hw : ((m₀ + 2 * r : ℕ) : ℝ) * (((m₀ + 2 * r : ℕ) : ℝ)⁻¹ * V (m₀ + 2 * r) ω) -
        (m₀ : ℝ) * ((m₀ : ℝ)⁻¹ * V m₀ ω) ≤
          3 * (k n : ℝ) * (δ / 4) + 2 * δ * (k n : ℝ) * |σ_sq| := by
      dsimp only [m₀, r, k]
      exact natFloor_window_diff_le (f := fun m ↦ (m : ℝ)⁻¹ * V m ω)
        (by positivity : 0 < δ / 4) hr_le_kn (Nat.floor_le (by positivity)) hnot.1.le hnot.2.le
    rw [mul_inv_cancel_left₀ hm₂_pos.ne', mul_inv_cancel_left₀ hm₀_pos.ne'] at hw
    have hk1 : 3 * (k n : ℝ) * (δ / 4) + 2 * δ * (k n : ℝ) * |σ_sq| ≤
        2 * (|σ_sq| + 1) * δ * (k n : ℝ) := by
      have h_nn : 0 ≤ δ * (k n : ℝ) := by positivity
      linarith
    dsimp only [K] at hω; linarith
  have hprob_K : P.real {ω | K < ∑ j ∈ Finset.Ico m₀ (m₀ + 2 * r), v j ω} ≤ η / 8 + η / 8 :=
    (measureReal_mono hIco_sub).trans <| (measureReal_union_le _ _).trans <| add_le_add
      (hM₁ (m₀ + 2 * r) (hm₀_ge_M₁.trans (Nat.le_add_right _ _))).le (hM₁ m₀ hm₀_ge_M₁).le
  have hM_diff (u : ℕ) (ω : Ω) : M (m₀ + u) ω - M m₀ ω = ∑ q ∈ Finset.range u, d (m₀ + q) ω := by
    have hadd := Finset.sum_range_add (fun j ↦ d j ω) m₀ u; dsimp only [M]; linarith
  have hmax_W : P.real {ω | (∑ j ∈ Finset.Ico m₀ (m₀ + 2 * r), v j ω ≤ K) ∧
      ∃ u ≤ 2 * r, (ε / 2) * √(k n : ℝ) ≤ |M (m₀ + u) ω - M m₀ ω|} ≤ η / 4 := by
    simp_rw [hM_diff]
    refine (hdv.measureReal_exists_le_abs_sum_ge_le m₀ (2 * r) (by positivity)
      (by positivity)).trans ?_
    rw [inv_pow, mul_pow, Real.sq_sqrt hkn_pos.le]
    refine (le_of_eq ?_).trans hδ_bound
    dsimp only [K]; field_simp [hε.ne', hkn_pos.ne']; ring
  have hosc_le : P.real {ω | ∃ u ≤ 2 * r, (ε / 2) * √(k n : ℝ) ≤ |M (m₀ + u) ω - M m₀ ω|} ≤
      η / 4 + (η / 8 + η / 8) :=
    (measureReal_mono fun ω hω ↦ (le_or_gt (∑ j ∈ Finset.Ico m₀ (m₀ + 2 * r), v j ω) K).imp
      (fun hle ↦ ⟨hle, hω⟩) id).trans
      ((measureReal_union_le _ _).trans (add_le_add hmax_W hprob_K))
  have hsub := random_index_window_subset (M := M) (τ := τ) hlam hδ_pos hδ_le_q hbn_pos
    hkn_pos hkn_gt_δ (ε := ε)
  have htot : P.real
      {ω | ε ≤ dist ((√(k n : ℝ))⁻¹ * M (τ n ω) ω) ((√(k n : ℝ))⁻¹ * M (k n) ω)} ≤
        η / 4 + (η / 4 + (η / 8 + η / 8)) :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (le_of_lt hτ_small) hosc_le))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact htot.trans_lt (by linarith)

/-- **Predictable-quadratic-variation random-index martingale weak convergence (general
deterministic scale, without global `L²` integrability)**: let `(d, v)` satisfy
`IsLocallySqIntegrableMartingaleDiff d v ℱ P` on a probability space `(Ω, P)`, and put
`M m ω := ∑ j ∈ Finset.range m, d j ω`. If `(√m)⁻¹ * M m → Z` in distribution,
`(m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j → σ_sq` in `P`-measure, `a n → +∞`, `lam > 0`, and
`τ n / a n → lam` in `P`-measure (`∀ n, AEMeasurable (τ n) P`), then
`(√(a n * lam))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff_of_tendsto
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ} {τ : ℕ → Ω → ℕ}
    {σ_sq lam : ℝ} (hdv : IsLocallySqIntegrableMartingaleDiff d v ℱ P)
    (hMZ : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, d j ω)
      atTop Z (fun _ ↦ P) P')
    (hv_prob : TendstoInMeasure P (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω)
      atTop (fun _ ↦ σ_sq))
    (ha : Tendsto a atTop atTop) (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτa : TendstoInMeasure P (fun n ω ↦ (τ n ω : ℝ) / a n) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(a n * lam))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_mul_of_stopped_natFloor_diff
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((hdv.stronglyMeasurable_diff j).mono (ℱ.le (j + 1))).aemeasurable)
    hMZ ha hlam hτ fun _ hε ↦
      tendsto_measureReal_stopped_martingaleDiff_natFloor_diff hdv hv_prob ha hlam hτa hε

/-- **Predictable-quadratic-variation random-index martingale weak convergence** (without global
`𝔼[M_n²] < ∞`): if `(d, v)` satisfies `IsLocallySqIntegrableMartingaleDiff d v ℱ P` on `(Ω, P)`,
`(√m)⁻¹ * ∑ j ∈ Finset.range m, d j ω → Z` in distribution,
`(m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω → σ_sq` in `P`-measure, and `P`-a.e. measurable random
indices `τ n` satisfy `τ n / n → lam > 0` in `P`-measure, then
`(√(n * lam))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hdv : IsLocallySqIntegrableMartingaleDiff d v ℱ P)
    (hMZ : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, d j ω)
      atTop Z (fun _ ↦ P) P')
    (hv_prob : TendstoInMeasure P (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω)
      atTop (fun _ ↦ σ_sq))
    (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτ_prob : TendstoInMeasure P (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√((n : ℝ) * lam))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff_of_tendsto
    hdv hMZ hv_prob tendsto_natCast_atTop_atTop hlam hτ hτ_prob

/-- **Randomly normalized predictable-quadratic-variation martingale weak convergence**: under the
hypotheses of `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff`,
`(√(τ n ω : ℝ))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω → Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_martingaleDiff
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {d v : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {τ : ℕ → Ω → ℕ} {σ_sq lam : ℝ}
    (hdv : IsLocallySqIntegrableMartingaleDiff d v ℱ P)
    (hMZ : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, d j ω)
      atTop Z (fun _ ↦ P) P')
    (hv_prob : TendstoInMeasure P (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω)
      atTop (fun _ ↦ σ_sq))
    (hlam : 0 < lam) (hτ : ∀ n, AEMeasurable (τ n) P)
    (hτ_prob : TendstoInMeasure P (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ lam)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(τ n ω : ℝ))⁻¹ * ∑ j ∈ Finset.range (τ n ω), d j ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_randomIndex_of_det_scale
    (fun _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((hdv.stronglyMeasurable_diff j).mono (ℱ.le (j + 1))).aemeasurable)
    (tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff hdv hMZ hv_prob hlam hτ hτ_prob)
    tendsto_natCast_atTop_atTop hlam hτ hτ_prob

end LocallySqIntegrableMartingaleDiff

end ProbabilityTheory

end
