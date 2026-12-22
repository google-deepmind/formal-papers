module

public import PaperLib.NumberTheory.Analytic.LogarithmicMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import Mathlib.Analysis.PSeries

/-!
# Logarithmic-Measure Borel Growth Theory

This module develops reusable real-analytic growth lemmas with exceptional sets of finite
logarithmic measure (`MeasureTheory.HasFiniteLogMeasure`) for non-decreasing functions on rays
$[r_0, \infty) \subseteq \mathbb{R}$:

1. **Structural properties of `HasFiniteLogMeasure`**: frequent avoidance at $+\infty$
   (`MeasureTheory.HasFiniteLogMeasure.frequently_notMem`), tail decay of the logarithmic measure
   `logMeasure (E ∩ Set.Ici R) → 0`
   (`MeasureTheory.HasFiniteLogMeasure.tendsto_logMeasure_inter_Ici`),
   countable diagonalization (`MeasureTheory.exists_hasFiniteLogMeasure_diagonal`), and
   translation invariance (`MeasureTheory.HasFiniteLogMeasure.preimage_add_const`,
   `MeasureTheory.HasFiniteLogMeasure.preimage_sub_const`).
2. **Cherry–Ye logarithmic Borel growth lemma**: for `0 ≤ r₀`, `MonotoneOn T (Set.Ici r₀)` with
   `Real.exp 1 ≤ T r`, and `ε > 0`, the exceptional set where
   `T (r * (1 + (Real.log (T r)) ^ (-(1 + ε)))) > Real.exp 1 * T r` is measurable and has finite
   logarithmic measure (`MeasureTheory.exists_hasFiniteLogMeasure_cherry_ye`), together with an
   eventual version for arbitrary `r₀`
   (`exists_hasFiniteLogMeasure_cherry_ye_eventually`).
3. **Halburd–Korhonen–Tohge hyper-order shift lemma**: logarithmic hyper-order
   `MeasureTheory.logHyperOrder` (`logHyperOrder_def`, `logHyperOrder_congr_eventuallyEq`,
   `logHyperOrder_le_ofReal_iff`, `logHyperOrder_le_of_eventually_le`) and the shift difference
   bound `|T (r + c) - T r| ≤ ε * (T r / r ^ σ)` outside a measurable set of finite logarithmic
   measure for `logHyperOrder T < 1` and `σ < 1 - logHyperOrder T`
   (`MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le`,
   `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_real`,
   `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one`).
4. **Non-vacuity and sharpness witnesses**: zero hyper-order witnesses (`logHyperOrder_id_eq_zero`,
   `logHyperOrder_exp_log_sq_eq_zero`), positive sub-unit hyper-order witness
   (`logHyperOrder_exp_rpow_eq`, `hasFiniteLogMeasure_shift_exp_sqrt_witness`), Cherry–Ye
   witness (`hasFiniteLogMeasure_cherry_ye_exp_witness`), and sharpness counterexamples at and above
   hyper-order `1` (`logHyperOrder_exp_eq_one`, `not_exists_hasFiniteLogMeasure_shift_exp`,
   `logHyperOrder_exp_exp_eq_top`, `not_exists_hasFiniteLogMeasure_shift_exp_exp`).

## Main declarations

* `MeasureTheory.HasFiniteLogMeasure.frequently_notMem`
* `MeasureTheory.HasFiniteLogMeasure.tendsto_logMeasure_inter_Ici`
* `MeasureTheory.exists_hasFiniteLogMeasure_diagonal`
* `MeasureTheory.HasFiniteLogMeasure.preimage_add_const`
* `MeasureTheory.HasFiniteLogMeasure.preimage_sub_const`
* `MeasureTheory.exists_hasFiniteLogMeasure_cherry_ye`
* `MeasureTheory.exists_hasFiniteLogMeasure_cherry_ye_eventually`
* `MeasureTheory.logHyperOrder`, `MeasureTheory.logHyperOrder_def`
* `MeasureTheory.logHyperOrder_congr_eventuallyEq`
* `MeasureTheory.logHyperOrder_le_ofReal_iff`
* `MeasureTheory.logHyperOrder_le_of_eventually_le`
* `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le`
* `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_real`
* `MeasureTheory.exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one`
* `MeasureTheory.logHyperOrder_id_eq_zero`, `MeasureTheory.logHyperOrder_exp_log_sq_eq_zero`,
  `MeasureTheory.logHyperOrder_exp_rpow_eq`,
  `MeasureTheory.hasFiniteLogMeasure_shift_exp_sqrt_witness`,
  `MeasureTheory.hasFiniteLogMeasure_cherry_ye_exp_witness`,
  `MeasureTheory.logHyperOrder_exp_eq_one`,
  `MeasureTheory.not_exists_hasFiniteLogMeasure_shift_exp`,
  `MeasureTheory.logHyperOrder_exp_exp_eq_top`,
  `MeasureTheory.not_exists_hasFiniteLogMeasure_shift_exp_exp`

## References

* Risto Korhonen, Chengliang Tan, *n-th Tropical Nevanlinna Theory*, arXiv:2602.03500 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Closure, Tail Decay, Diagonalization, and Translation of `HasFiniteLogMeasure` -/

/-- Any set of finite logarithmic measure is avoided frequently as `r → +∞`. -/
theorem HasFiniteLogMeasure.frequently_notMem {E : Set ℝ} (hE : HasFiniteLogMeasure E) :
    ∃ᶠ r in Filter.atTop, r ∉ E := by
  by_contra hnot
  have hev : ∀ᶠ r in Filter.atTop, r ∈ E := by simpa [Filter.not_frequently] using hnot
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact not_hasFiniteLogMeasure_Ici M (hE.mono hM)

/-- If `E` has finite logarithmic measure, then `logMeasure (E ∩ Set.Ici R) → 0` as
`R → +∞`. -/
theorem HasFiniteLogMeasure.tendsto_logMeasure_inter_Ici {E : Set ℝ}
    (hE : HasFiniteLogMeasure E) :
    Filter.Tendsto (fun R : ℝ ↦ logMeasure (E ∩ Set.Ici R)) Filter.atTop (𝓝 0) := by
  let M : Set ℝ := toMeasurable logMeasure E
  let s : ℕ → Set ℝ := fun n ↦ M ∩ Set.Ici (n : ℝ)
  have hs_meas : ∀ n : ℕ, NullMeasurableSet (s n) logMeasure := fun n ↦
    ((measurableSet_toMeasurable logMeasure E).inter measurableSet_Ici).nullMeasurableSet
  have hs_anti : Antitone s := fun m n hmn ↦
    Set.inter_subset_inter_right M (Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn))
  have hs_fin : ∃ n : ℕ, logMeasure (s n) ≠ ⊤ := by
    refine ⟨0, ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)⟩
    rw [measure_toMeasurable]
    exact (hasFiniteLogMeasure_iff.mp hE).ne
  have hs_inter : (⋂ n : ℕ, s n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, fun hmem ↦ by linarith [show (n : ℝ) ≤ x from hmem.2]⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ logMeasure (s n)) Filter.atTop (𝓝 0) := by
    have ht : Filter.Tendsto (logMeasure ∘ s) Filter.atTop (𝓝 (logMeasure (⋂ n : ℕ, s n))) :=
      tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
    rw [hs_inter, measure_empty] at ht
    exact ht
  rw [ENNReal.tendsto_nhds_zero] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend ε hε)
  refine Filter.eventually_atTop.mpr ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_le_floor : N ≤ Nat.floor R := Nat.le_floor hR
  have hfloor_le : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (hN_nonneg.trans hR)
  have hsub : E ∩ Set.Ici R ⊆ s (Nat.floor R) :=
    Set.inter_subset_inter (subset_toMeasurable logMeasure E) (Set.Ici_subset_Ici.mpr hfloor_le)
  exact (measure_mono hsub).trans (hN (Nat.floor R) hN_le_floor)

/-- Countable diagonalization for `HasFiniteLogMeasure`: any sequence `(E n)` of sets of finite
logarithmic measure is eventually absorbed into a single set `E'` of finite logarithmic measure
(measurable whenever each `E n` is measurable). -/
theorem exists_hasFiniteLogMeasure_diagonal {E : ℕ → Set ℝ}
    (hE : ∀ n : ℕ, HasFiniteLogMeasure (E n)) :
    ∃ E' : Set ℝ, ((∀ n : ℕ, MeasurableSet (E n)) → MeasurableSet E') ∧
      HasFiniteLogMeasure E' ∧ ∀ n : ℕ, ∃ R₀ : ℝ, ∀ r ≥ R₀, r ∈ E n → r ∈ E' := by
  classical
  have hthresh : ∀ n : ℕ, ∃ R : ℝ,
      logMeasure (E n ∩ Set.Ici R) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact ((ENNReal.tendsto_nhds_zero.mp (hE n).tendsto_logMeasure_inter_Ici) _ hpos).exists
  let R : ℕ → ℝ := fun n ↦ (hthresh n).choose
  let E' : Set ℝ := ⋃ n : ℕ, E n ∩ Set.Ici (R n)
  refine ⟨E', fun hmeas ↦ MeasurableSet.iUnion fun n ↦ (hmeas n).inter measurableSet_Ici, ?_, ?_⟩
  · refine HasFiniteLogMeasure.iUnion_of_summable (b := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) ?_ ?_
    · exact summable_geometric_two.comp_injective Nat.succ_injective
    · exact fun n ↦ (hthresh n).choose_spec
  · exact fun n ↦ ⟨R n, fun r hr hmem ↦ Set.mem_iUnion.mpr ⟨n, hmem, hr⟩⟩

/-- Additive translation preserves `HasFiniteLogMeasure`. -/
theorem HasFiniteLogMeasure.preimage_add_const {E : Set ℝ} (hE : HasFiniteLogMeasure E)
    (c : ℝ) : HasFiniteLogMeasure ((fun r : ℝ ↦ r + c) ⁻¹' E) := by
  let M : Set ℝ := toMeasurable logMeasure E
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable logMeasure E
  have hEM : E ⊆ M := subset_toMeasurable logMeasure E
  have hM_fin : logMeasure M < ⊤ := by rwa [measure_toMeasurable, ← hasFiniteLogMeasure_iff]
  let R₀ : ℝ := 2 + 2 * |c|
  have hR₀_ge2 : 2 ≤ R₀ := by linarith [abs_nonneg c]
  let A : Set ℝ := (fun r : ℝ ↦ r + c) ⁻¹' M ∩ Set.Ici R₀
  have hA_meas : MeasurableSet A :=
    ((measurable_id.add_const c) hM_meas).inter measurableSet_Ici
  have hA_sub2 : A ⊆ Set.Ici (2 : ℝ) := fun r hr ↦ hR₀_ge2.trans hr.2
  have hA_fin : HasFiniteLogMeasure A := by
    rw [hasFiniteLogMeasure_iff, logMeasure_def, withDensity_apply _ hA_meas,
      Measure.restrict_restrict hA_meas, Set.inter_eq_left.mpr hA_sub2,
      ← lintegral_indicator hA_meas]
    have hpt : ∀ r : ℝ,
        A.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) r ≤
          (M ∩ Set.Ici (2 : ℝ)).indicator (fun t : ℝ ↦ 2 * ENNReal.ofReal t⁻¹) (r + c) := by
      intro r
      by_cases hrA : r ∈ A
      · have hrR₀ : R₀ ≤ r := hrA.2
        have hr_pos : 0 < r := by linarith
        have hrc_ge2 : (2 : ℝ) ≤ r + c := by linarith [neg_abs_le c]
        have hrc_pos : 0 < r + c := by linarith
        have hinv : r⁻¹ ≤ 2 * (r + c)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hrc_pos]
          calc r⁻¹ * (r + c) ≤ r⁻¹ * (2 * r) :=
                mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) (by positivity)
            _ = 2 := by
                rw [mul_comm 2 r, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        rw [Set.indicator_of_mem hrA, Set.indicator_of_mem (show r + c ∈ M ∩ Set.Ici (2 : ℝ) from
          ⟨hrA.1, hrc_ge2⟩)]
        calc ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal (2 * (r + c)⁻¹) := ENNReal.ofReal_le_ofReal hinv
          _ = 2 * ENNReal.ofReal (r + c)⁻¹ := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      · rw [Set.indicator_of_notMem hrA]
        exact bot_le
    calc ∫⁻ r, A.indicator (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) r
        ≤ ∫⁻ r, (M ∩ Set.Ici (2 : ℝ)).indicator (fun t : ℝ ↦ 2 * ENNReal.ofReal t⁻¹) (r + c) :=
          lintegral_mono hpt
      _ = ∫⁻ t, (M ∩ Set.Ici (2 : ℝ)).indicator (fun t : ℝ ↦ 2 * ENNReal.ofReal t⁻¹) t :=
          lintegral_add_right_eq_self _ c
      _ = ∫⁻ t in M ∩ Set.Ici (2 : ℝ), 2 * ENNReal.ofReal t⁻¹ :=
          lintegral_indicator (hM_meas.inter measurableSet_Ici)
            (fun t : ℝ ↦ 2 * ENNReal.ofReal t⁻¹)
      _ = 2 * ∫⁻ t in M ∩ Set.Ici (2 : ℝ), ENNReal.ofReal t⁻¹ :=
          lintegral_const_mul _ ((measurable_id.inv).ennreal_ofReal)
      _ = 2 * logMeasure M := by
          rw [logMeasure_def, withDensity_apply _ hM_meas, Measure.restrict_restrict hM_meas]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hM_fin
  have hsub : (fun r : ℝ ↦ r + c) ⁻¹' E ⊆ (Set.Iio (2 : ℝ) ∪ Set.Icc (2 : ℝ) R₀) ∪ A := by
    intro r hr
    by_cases hrR₀ : R₀ ≤ r
    · exact Or.inr ⟨hEM hr, hrR₀⟩
    · have hlt : r < R₀ := lt_of_not_ge hrR₀
      rcases lt_or_ge r 2 with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr ⟨h2, hlt.le⟩)
  have hIio2 : HasFiniteLogMeasure (Set.Iio (2 : ℝ)) := by simp [hasFiniteLogMeasure_iff]
  exact ((hIio2.union (hasFiniteLogMeasure_Icc 2 R₀)).union hA_fin).mono hsub

/-- Additive subtraction preserves `HasFiniteLogMeasure`. -/
theorem HasFiniteLogMeasure.preimage_sub_const {E : Set ℝ} (hE : HasFiniteLogMeasure E)
    (c : ℝ) : HasFiniteLogMeasure ((fun r : ℝ ↦ r - c) ⁻¹' E) := by
  simpa [sub_eq_add_neg] using hE.preimage_add_const (-c)

/-! ### Cherry–Ye Logarithmic Borel Growth Lemma -/

private lemma cherry_ye_step_volume_le {u₀ B ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Set.Ici u₀))
    (htail_sum : Summable (fun m : ℕ ↦ ((m + 1 : ℝ)) ^ (-(1 + ε)))) :
    let tail : ℕ → ℝ := fun k ↦ ∑' m : ℕ, ((m + k + 1 : ℝ)) ^ (-(1 + ε))
    ∀ (n k : ℕ) (a : ℝ) (S : Set ℝ), u₀ ≤ a →
      S ⊆ {u ∈ Set.Ici u₀ | φ u + 1 < φ (u + (φ u) ^ (-(1 + ε)))} ∩ Set.Icc a B →
      ∀ η > 0, (∀ x ∈ S, η ≤ (φ x) ^ (-(1 + ε))) → B - a < (n : ℝ) * η →
      (k : ℝ) + 1 ≤ φ a →
      ∀ δ > 0, volume S ≤ ENNReal.ofReal (δ / 2 ^ (k + 1) + tail k) := by
  intro tail n
  induction n with
  | zero =>
    intro k a S _ hS η hη _ hlen _ δ hδ
    rw [Nat.cast_zero, zero_mul] at hlen
    have hEmpty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      by linarith [(hS hx).2.1, (hS hx).2.2]
    rw [hEmpty, measure_empty]
    exact bot_le
  | succ n ih =>
    intro k a S ha hS η hη hstep hlen hφa δ hδ
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hbdd : BddBelow S := ⟨a, fun y hy ↦ (hS hy).2.1⟩
    obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < δ / 2 ^ (k + 2)))
    have hax : a ≤ x := (hS hxS).2.1
    have hφx_ge : (k : ℝ) + 1 ≤ φ x := hφa.trans (hmono ha (ha.trans hax) hax)
    have hφx_pos : 0 < φ x := lt_of_lt_of_le (by positivity) hφx_ge
    let a' : ℝ := x + (φ x) ^ (-(1 + ε))
    have ha'_ge : u₀ ≤ a' := by
      have : 0 < (φ x) ^ (-(1 + ε)) := Real.rpow_pos_of_pos hφx_pos _
      linarith [ha.trans hax]
    have hφa'_ge : ((k + 1 : ℕ) : ℝ) + 1 ≤ φ a' := by
      have hjump := (hS hxS).1.2
      push_cast
      linarith
    have hvol_S' := ih (k + 1) a' (S ∩ Set.Ici a') ha'_ge
      (fun y hy ↦ ⟨(hS hy.1).1, hy.2, (hS hy.1).2.2⟩) η hη (fun y hy ↦ hstep y hy.1)
      (by have := hstep x hxS; push_cast at hlen; dsimp only [a']; linarith)
      hφa'_ge δ hδ
    have hcov : S ⊆ Set.Icc (x - δ / 2 ^ (k + 2)) a' ∪ (S ∩ Set.Ici a') := fun y hy ↦
      (lt_or_ge y a').imp (fun hlt ↦ ⟨by linarith [csInf_le hbdd hy], hlt.le⟩)
        (fun hge ↦ ⟨hy, hge⟩)
    have hstep_le : (φ x) ^ (-(1 + ε)) ≤ ((k : ℝ) + 1) ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hφx_ge (by linarith)
    have htail_eq : tail k = ((k : ℝ) + 1) ^ (-(1 + ε)) + tail (k + 1) := by
      have hsum_k : Summable (fun m : ℕ ↦ ((m + k + 1 : ℝ)) ^ (-(1 + ε))) := by
        have h1 := (summable_nat_add_iff k).mpr htail_sum
        refine h1.congr fun m ↦ ?_
        push_cast; ring_nf
      rw [show tail k = ∑' m : ℕ, ((m + k + 1 : ℝ)) ^ (-(1 + ε)) from rfl,
        hsum_k.tsum_eq_zero_add]
      congr 1
      · simp
      · dsimp only [tail]
        refine tsum_congr fun m ↦ ?_
        push_cast; ring_nf
    calc volume S
        ≤ volume (Set.Icc (x - δ / 2 ^ (k + 2)) a') + volume (S ∩ Set.Ici a') :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ / 2 ^ (k + 2) + (φ x) ^ (-(1 + ε))) +
            ENNReal.ofReal (δ / 2 ^ (k + 2) + tail (k + 1)) := by
          rw [Real.volume_Icc, show a' - (x - δ / 2 ^ (k + 2)) =
            δ / 2 ^ (k + 2) + (φ x) ^ (-(1 + ε)) by dsimp only [a']; ring]
          exact add_le_add le_rfl hvol_S'
      _ = ENNReal.ofReal ((δ / 2 ^ (k + 2) + (φ x) ^ (-(1 + ε))) +
            (δ / 2 ^ (k + 2) + tail (k + 1))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (δ / 2 ^ (k + 1) + tail k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : δ / 2 ^ (k + 2) + δ / 2 ^ (k + 2) = δ / 2 ^ (k + 1) := by
            rw [pow_succ _ (k + 1)]; ring
          linarith

/-- **Cherry–Ye logarithmic Borel growth lemma** (unshifted ray version): for `0 ≤ r₀`,
`T : ℝ → ℝ` monotone on `[r₀, ∞)` with `exp 1 ≤ T r` on `[r₀, ∞)`, and `ε > 0`, the exceptional
set `{r ∈ Set.Ici r₀ | Real.exp 1 * T r < T (r * (1 + (Real.log (T r)) ^ (-(1 + ε))))}` is
measurable and has finite logarithmic measure. -/
theorem exists_hasFiniteLogMeasure_cherry_ye {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {T : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Set.Ici r₀)) (hT_ge : ∀ r ≥ r₀, Real.exp 1 ≤ T r)
    {ε : ℝ} (hε : 0 < ε) :
    let E : Set ℝ :=
      {r ∈ Set.Ici r₀ | Real.exp 1 * T r < T (r * (1 + (Real.log (T r)) ^ (-(1 + ε))))}
    MeasurableSet E ∧ HasFiniteLogMeasure E := by
  intro E
  let T_ext : ℝ → ℝ := fun r ↦ T (max r r₀)
  have hT_ext_mono : Monotone T_ext := fun x y hxy ↦
    hT_mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right r₀ hxy)
  have hT_ext_meas : Measurable T_ext := hT_ext_mono.measurable
  have hE_eq : E = Set.Ici r₀ ∩ {r : ℝ |
      Real.exp 1 * T_ext r < T_ext (r * (1 + (Real.log (T_ext r)) ^ (-(1 + ε))))} := by
    ext r
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici]
    refine and_congr_right fun hr ↦ ?_
    have h1 : T_ext r = T r := congrArg T (max_eq_left hr)
    have hlog_pos : 0 < Real.log (T r) := by
      have hge1 : (1 : ℝ) ≤ Real.log (T r) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hT_ge r hr)
      linarith
    have harg_ge : r₀ ≤ r * (1 + (Real.log (T r)) ^ (-(1 + ε))) := by
      have hfac : 1 ≤ 1 + (Real.log (T r)) ^ (-(1 + ε)) := by
        linarith [Real.rpow_pos_of_pos hlog_pos (-(1 + ε))]
      calc r₀ ≤ r := hr
        _ = r * 1 := (mul_one r).symm
        _ ≤ r * (1 + (Real.log (T r)) ^ (-(1 + ε))) :=
            mul_le_mul_of_nonneg_left hfac (hr₀.trans hr)
    have h2 : T_ext (r * (1 + (Real.log (T_ext r)) ^ (-(1 + ε)))) =
        T (r * (1 + (Real.log (T r)) ^ (-(1 + ε)))) := by
      rw [h1]; exact congrArg T (max_eq_left harg_ge)
    rw [h2, h1]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine measurableSet_Ici.inter (measurableSet_lt (measurable_const.mul hT_ext_meas) ?_)
    exact hT_ext_meas.comp (measurable_id.mul (measurable_const.add
      ((Real.measurable_log.comp hT_ext_meas).pow_const _)))
  refine ⟨hE_meas, ?_⟩
  let R₀ : ℝ := max r₀ 2
  have hR₀_ge_r₀ : r₀ ≤ R₀ := le_max_left _ _
  have hR₀_ge2 : 2 ≤ R₀ := le_max_right _ _
  let u₀ : ℝ := Real.log R₀
  let φ : ℝ → ℝ := fun u ↦ Real.log (T (Real.exp u))
  have hφ_mono : MonotoneOn φ (Set.Ici u₀) := fun x hx y hy hxy ↦ by
    have hx_ge : r₀ ≤ Real.exp x := hR₀_ge_r₀.trans (by
      rw [← Real.exp_log (by linarith : 0 < R₀)]
      exact Real.exp_le_exp.mpr hx)
    have hy_ge : r₀ ≤ Real.exp y := hR₀_ge_r₀.trans (by
      rw [← Real.exp_log (by linarith : 0 < R₀)]
      exact Real.exp_le_exp.mpr hy)
    exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (hT_ge _ hx_ge))
      (hT_mono hx_ge hy_ge (Real.exp_le_exp.mpr hxy))
  have hφ₀ : 1 ≤ φ u₀ := by
    have hR₀_eq : Real.exp u₀ = R₀ := Real.exp_log (by linarith)
    simpa [φ, hR₀_eq, Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (hT_ge R₀ hR₀_ge_r₀)
  let F : Set ℝ := {u ∈ Set.Ici u₀ | φ u + 1 < φ (u + (φ u) ^ (-(1 + ε)))}
  have htail_sum : Summable (fun m : ℕ ↦ ((m + 1 : ℝ)) ^ (-(1 + ε))) := by
    have hs : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(1 + ε))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  let tail : ℕ → ℝ := fun k ↦ ∑' m : ℕ, ((m + k + 1 : ℝ)) ^ (-(1 + ε))
  have hfin_bound : ∀ N : ℕ, volume (F ∩ Set.Icc u₀ (u₀ + N)) ≤ ENNReal.ofReal (tail 0) :=
    fun N ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let B : ℝ := u₀ + N
    have hu₀B1 : u₀ ≤ B + 1 := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hφB1_pos : 0 < φ (B + 1) :=
      lt_of_lt_of_le zero_lt_one (hφ₀.trans (hφ_mono le_rfl hu₀B1 hu₀B1))
    let η : ℝ := (φ (B + 1)) ^ (-(1 + ε))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hφB1_pos _
    let n : ℕ := Nat.floor ((B - u₀) / η) + 1
    have hstep_F : ∀ x ∈ F ∩ Set.Icc u₀ B, η ≤ (φ x) ^ (-(1 + ε)) := fun x hx ↦ by
      have hx_pos : 0 < φ x := lt_of_lt_of_le zero_lt_one (hφ₀.trans (hφ_mono le_rfl hx.2.1 hx.2.1))
      exact Real.rpow_le_rpow_of_nonpos hx_pos
        (hφ_mono hx.2.1 hu₀B1 (hx.2.2.trans (by linarith))) (by linarith)
    have hvol := cherry_ye_step_volume_le hε hφ_mono htail_sum n 0 u₀
      (F ∩ Set.Icc u₀ B) le_rfl Set.Subset.rfl η hη_pos hstep_F
      ((div_lt_iff₀ hη_pos).mp (by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _))
      (by simpa using hφ₀) (2 * (δ : ℝ)) (by positivity)
    rwa [pow_one, show (2 * (δ : ℝ)) / 2 + tail 0 = tail 0 + (δ : ℝ) by ring,
      ENNReal.ofReal_add (tsum_nonneg fun m ↦ by positivity) δ.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] at hvol
  have hF_union : (⋃ N : ℕ, F ∩ Set.Icc u₀ (u₀ + N)) = F := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨_, huF, _⟩ ↦ huF, fun huF ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (u - u₀)
    exact ⟨N, huF, huF.1, by linarith⟩
  have hvol_F : volume F ≤ ENNReal.ofReal (tail 0) := by
    rw [← hF_union]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop fun i j hij u hu ↦
      ⟨hu.1, hu.2.1, hu.2.2.trans (by gcongr)⟩) (Filter.Eventually.of_forall hfin_bound)
  have hpre_sub : Real.exp ⁻¹' (E ∩ Set.Ici R₀) ∩ Set.Ici (Real.log 2) ⊆ F := by
    intro u ⟨⟨huE, huR₀⟩, _⟩
    have hu_ge : u₀ ≤ u := by
      rw [← Real.log_exp u]
      exact Real.log_le_log (by linarith) huR₀
    have hexp_r₀ : r₀ ≤ Real.exp u := hR₀_ge_r₀.trans huR₀
    have hTu_ge : Real.exp 1 ≤ T (Real.exp u) := hT_ge _ hexp_r₀
    have hφu_ge1 : 1 ≤ φ u := by
      simpa [φ, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hTu_ge
    have hlog_lhs : φ u + 1 = Real.log (Real.exp 1 * T (Real.exp u)) := by
      rw [Real.log_mul (Real.exp_ne_zero 1) (lt_of_lt_of_le (Real.exp_pos 1) hTu_ge).ne',
        Real.log_exp, add_comm]
    have harg_le : Real.exp u * (1 + (φ u) ^ (-(1 + ε))) ≤
        Real.exp (u + (φ u) ^ (-(1 + ε))) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((φ u) ^ (-(1 + ε)))])
        (Real.exp_pos u).le
    have harg_ge : r₀ ≤ Real.exp u * (1 + (φ u) ^ (-(1 + ε))) := by
      have hfac : 1 ≤ 1 + (φ u) ^ (-(1 + ε)) := by
        linarith [Real.rpow_pos_of_pos (by linarith : 0 < φ u) (-(1 + ε))]
      calc r₀ ≤ Real.exp u := hexp_r₀
        _ = Real.exp u * 1 := (mul_one _).symm
        _ ≤ Real.exp u * (1 + (φ u) ^ (-(1 + ε))) :=
            mul_le_mul_of_nonneg_left hfac (Real.exp_pos u).le
    have hT_lt : Real.exp 1 * T (Real.exp u) <
        T (Real.exp (u + (φ u) ^ (-(1 + ε)))) :=
      huE.2.trans_le (hT_mono harg_ge (harg_ge.trans harg_le) harg_le)
    refine ⟨hu_ge, ?_⟩
    rw [hlog_lhs]
    exact Real.log_lt_log (mul_pos (Real.exp_pos 1) (lt_of_lt_of_le (Real.exp_pos 1) hTu_ge)) hT_lt
  have hE_tail : HasFiniteLogMeasure (E ∩ Set.Ici R₀) := by
    rw [hasFiniteLogMeasure_iff, logMeasure_apply]
    exact (measure_mono hpre_sub).trans_lt (hvol_F.trans_lt ENNReal.ofReal_lt_top)
  have hE_cov : E ⊆ (Set.Iio (2 : ℝ) ∪ Set.Icc (2 : ℝ) R₀) ∪ (E ∩ Set.Ici R₀) := fun r hr ↦ by
    rcases lt_or_ge r R₀ with hlt | hge
    · rcases lt_or_ge r 2 with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr ⟨h2, hlt.le⟩)
    · exact Or.inr ⟨hr, hge⟩
  have hIio2 : HasFiniteLogMeasure (Set.Iio (2 : ℝ)) := by simp [hasFiniteLogMeasure_iff]
  exact ((hIio2.union (hasFiniteLogMeasure_Icc 2 R₀)).union hE_tail).mono hE_cov

/-- Eventual Cherry–Ye logarithmic Borel growth lemma for `T` monotone on `[r₀, ∞)` and
eventually at least `Real.exp 1` (with no sign restriction on `r₀`). -/
theorem exists_hasFiniteLogMeasure_cherry_ye_eventually {r₀ : ℝ} {T : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Set.Ici r₀))
    (hT_ge : ∀ᶠ r in Filter.atTop, Real.exp 1 ≤ T r) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ᶠ r in Filter.atTop, r ∉ E →
        T (r * (1 + (Real.log (T r)) ^ (-(1 + ε)))) ≤ Real.exp 1 * T r := by
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hT_ge
  let r₁ : ℝ := max r₀ (max R₁ 0)
  have hr₁_nonneg : 0 ≤ r₁ := le_trans (le_max_right R₁ 0) (le_max_right r₀ _)
  have hmono₁ : MonotoneOn T (Set.Ici r₁) :=
    hT_mono.mono (Set.Ici_subset_Ici.mpr (le_max_left _ _))
  have hge₁ : ∀ r ≥ r₁, Real.exp 1 ≤ T r :=
    fun r hr ↦ hR₁ r ((le_trans (le_max_left R₁ 0) (le_max_right r₀ _)).trans hr)
  obtain ⟨hmeas, hfin⟩ := exists_hasFiniteLogMeasure_cherry_ye hr₁_nonneg hmono₁ hge₁ hε
  refine ⟨_, hmeas, hfin, Filter.eventually_atTop.mpr ⟨r₁, fun r hr hnot ↦ ?_⟩⟩
  by_contra hlt
  exact hnot ⟨hr, lt_of_not_ge hlt⟩

/-! ### Halburd–Korhonen–Tohge Hyper-Order Shift Lemma -/

/-- Logarithmic hyper-order of a real function `T : ℝ → ℝ`:
`limsup_{r → ∞} log⁺ (log⁺ (T r)) / log r` in `ℝ≥0∞`. -/
noncomputable def logHyperOrder (T : ℝ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (T r)) / Real.log r))
    Filter.atTop

/-- Definitional equality for `MeasureTheory.logHyperOrder`. -/
theorem logHyperOrder_def (T : ℝ → ℝ) :
    logHyperOrder T =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (T r)) / Real.log r))
        Filter.atTop :=
  rfl

/-- `MeasureTheory.logHyperOrder` depends only on the eventual behavior at `+∞`. -/
theorem logHyperOrder_congr_eventuallyEq {T₁ T₂ : ℝ → ℝ} (h : T₁ =ᶠ[Filter.atTop] T₂) :
    logHyperOrder T₁ = logHyperOrder T₂ := by
  refine Filter.limsup_congr (h.mono fun r hr ↦ ?_)
  rw [hr]

/-- Characterization of `logHyperOrder T ≤ ENNReal.ofReal ρ` for `0 ≤ ρ`: for every `ρ' > ρ`,
eventually `Real.posLog (Real.posLog (T r)) ≤ ρ' * Real.log r`. -/
theorem logHyperOrder_le_ofReal_iff {T : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    logHyperOrder T ≤ ENNReal.ofReal ρ ↔
      ∀ ρ' > ρ, ∀ᶠ r in Filter.atTop, Real.posLog (Real.posLog (T r)) ≤ ρ' * Real.log r := by
  rw [logHyperOrder_def, Filter.limsup_le_iff']
  refine ⟨fun h ρ' hρ' ↦ ?_, fun h y hy ↦ ?_⟩
  · have hlt : ENNReal.ofReal ρ < ENNReal.ofReal ρ' :=
      (ENNReal.ofReal_lt_ofReal_iff (hρ.trans_lt hρ')).mpr hρ'
    have h_ev := (h (ENNReal.ofReal ρ') hlt).and (Filter.eventually_gt_atTop (1 : ℝ))
    refine h_ev.mono fun r ⟨hle, hr1⟩ ↦ ?_
    have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    rw [ENNReal.ofReal_le_ofReal_iff (hρ.trans_lt hρ').le] at hle
    exact (div_le_iff₀ hlog_pos).mp hle
  · obtain ⟨q, hq_gt, hq_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hq_real_gt : ρ < (q : ℝ) := by
      have hq_pos : 0 < (q : ℝ) := by
        by_contra hle
        push Not at hle
        have hq0 : q = 0 := NNReal.coe_eq_zero.mp (le_antisymm hle q.coe_nonneg)
        subst hq0
        simp only [ENNReal.coe_zero] at hq_gt
        exact not_lt_of_ge bot_le hq_gt
      have := hq_gt
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hq_pos] at this
    have h_ev := (h (q : ℝ) hq_real_gt).and (Filter.eventually_gt_atTop (1 : ℝ))
    refine h_ev.mono fun r ⟨hle, hr1⟩ ↦ ?_
    have hdiv : Real.posLog (Real.posLog (T r)) / Real.log r ≤ (q : ℝ) :=
      (div_le_iff₀ (Real.log_pos hr1)).mpr hle
    exact (ENNReal.ofReal_le_ofReal hdiv).trans (by
      rw [ENNReal.ofReal_coe_nnreal]; exact hq_lt.le)

/-- Comparison principle for `MeasureTheory.logHyperOrder`: if eventually
`0 ≤ g r ∧ g r ≤ C * T r + D`, then `logHyperOrder g ≤ logHyperOrder T`. -/
theorem logHyperOrder_le_of_eventually_le {g T : ℝ → ℝ} (C D : ℝ)
    (h : ∀ᶠ r in Filter.atTop, 0 ≤ g r ∧ g r ≤ C * T r + D) :
    logHyperOrder g ≤ logHyperOrder T := by
  rcases eq_or_ne (logHyperOrder T) ⊤ with htop | hne
  · simp [htop]
  · let ρ : ℝ := (logHyperOrder T).toReal
    have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
    have hρ_eq : ENNReal.ofReal ρ = logHyperOrder T := ENNReal.ofReal_toReal hne
    rw [← hρ_eq, logHyperOrder_le_ofReal_iff hρ_nn]
    intro ρ' hρ'
    let ρ'' : ℝ := (ρ + ρ') / 2
    have hρ''_gt : ρ < ρ'' := by dsimp only [ρ'']; linarith
    have hT_ev := ((logHyperOrder_le_ofReal_iff hρ_nn).mp hρ_eq.ge) ρ'' hρ''_gt
    let K : ℝ := Real.log 2 + Real.posLog (Real.posLog (max 1 (|C| + |D| + 1))) + Real.log 2
    have hK_ev : ∀ᶠ r in Filter.atTop, K ≤ (ρ' - ρ'') * Real.log r := by
      have htend : Filter.Tendsto (fun r : ℝ ↦ (ρ' - ρ'') * Real.log r)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by dsimp only [ρ'']; linarith) Real.tendsto_log_atTop
      exact htend.eventually_ge_atTop K
    refine (h.and (hT_ev.and (hK_ev.and (Filter.eventually_gt_atTop (1 : ℝ))))).mono
      fun r ⟨⟨hg0, hg_le⟩, ⟨hT_le, ⟨hK_le, hr1⟩⟩⟩ ↦ ?_
    have hgr_le : g r ≤ (|C| + |D| + 1) * max 1 |T r| := by
      calc g r ≤ C * T r + D := hg_le
        _ ≤ |C| * |T r| + |D| := by
            linarith [le_abs_self (C * T r), abs_mul C (T r), le_abs_self D]
        _ ≤ |C| * max 1 |T r| + |D| * max 1 |T r| := by
            gcongr
            · exact le_max_right 1 |T r|
            · exact le_mul_of_one_le_right (abs_nonneg D) (le_max_left 1 |T r|)
        _ ≤ (|C| + |D| + 1) * max 1 |T r| := by nlinarith [le_max_left (1 : ℝ) |T r|]
    have hpos1 : Real.posLog (g r) ≤ Real.log (|C| + |D| + 1) + Real.posLog (T r) := by
      have h1 : Real.posLog (g r) ≤ Real.posLog ((|C| + |D| + 1) * max 1 |T r|) :=
        Real.posLog_le_posLog (by linarith) hgr_le
      have h2 := h1.trans (Real.posLog_mul (x := |C| + |D| + 1) (y := max 1 |T r|))
      have h_mul : Real.posLog (|C| + |D| + 1) = Real.log (|C| + |D| + 1) :=
        Real.posLog_eq_log (by
          rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg C, abs_nonneg D])
      have h_max : Real.posLog (max 1 |T r|) = Real.posLog (T r) := by
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact le_max_left 1 |T r|),
          ← Real.posLog_eq_log_max_one (abs_nonneg (T r)), Real.posLog_abs]
      linarith
    have hpos2 : Real.posLog (Real.posLog (g r)) ≤
        Real.log 2 + Real.posLog (Real.log (|C| + |D| + 1)) + Real.posLog (Real.posLog (T r)) := by
      have h1 : Real.posLog (Real.posLog (g r)) ≤
          Real.posLog (Real.log (|C| + |D| + 1) + Real.posLog (T r)) :=
        Real.posLog_le_posLog (by linarith [Real.posLog_nonneg (x := g r)]) hpos1
      exact h1.trans Real.posLog_add
    have h_cst : Real.posLog (Real.log (|C| + |D| + 1)) ≤
        Real.posLog (Real.posLog (max 1 (|C| + |D| + 1))) := by
      have h1_le : (1 : ℝ) ≤ |C| + |D| + 1 := by linarith [abs_nonneg C, abs_nonneg D]
      have hlog_nn : 0 ≤ Real.log (|C| + |D| + 1) := Real.log_nonneg h1_le
      have hle_max : Real.log (|C| + |D| + 1) ≤ Real.posLog (max 1 (|C| + |D| + 1)) := by
        have hpos_m : Real.posLog (max 1 (|C| + |D| + 1)) = Real.log (max 1 (|C| + |D| + 1)) :=
          Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact le_max_left _ _)
        rw [hpos_m]
        exact Real.log_le_log (by linarith) (le_max_right _ _)
      exact Real.posLog_le_posLog (by linarith) hle_max
    have hK_eq : K = Real.log 2 + Real.posLog (Real.posLog (max 1 (|C| + |D| + 1))) +
        Real.log 2 := rfl
    have hsum1 : Real.posLog (Real.posLog (g r)) ≤
        K + Real.posLog (Real.posLog (T r)) := by
      rw [hK_eq]
      calc Real.posLog (Real.posLog (g r))
          ≤ Real.log 2 + Real.posLog (Real.log (|C| + |D| + 1)) + Real.posLog (Real.posLog (T r)) :=
            hpos2
        _ ≤ Real.log 2 + Real.posLog (Real.posLog (max 1 (|C| + |D| + 1))) +
              Real.posLog (Real.posLog (T r)) := by gcongr
        _ ≤ Real.log 2 + Real.posLog (Real.posLog (max 1 (|C| + |D| + 1))) + Real.log 2 +
              Real.posLog (Real.posLog (T r)) := by
            linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hsum2 : K + Real.posLog (Real.posLog (T r)) ≤
        (ρ' - ρ'') * Real.log r + ρ'' * Real.log r := add_le_add hK_le hT_le
    linarith [hsum1, hsum2]

private lemma le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 1 with hx | hx
  · exact hx.trans (Real.one_le_exp Real.posLog_nonneg)
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hx.le),
      Real.exp_log (by linarith)]

private lemma greedy_shift_volume_le {φ : ℝ → ℝ} {R c Δ₀ : ℝ} (hc : 0 < c)
    (hφ_mono : MonotoneOn φ (Set.Ici R)) :
    ∀ (m : ℕ) (a : ℝ) (S : Set ℝ), R ≤ a → S ⊆ Set.Icc a (2 * R) →
      (∀ x ∈ S, φ x + Δ₀ < φ (x + c)) → φ (2 * R + c) - φ a < (m : ℝ) * Δ₀ →
      ∀ δ > 0, volume S ≤ ENNReal.ofReal (δ + (m : ℝ) * c) := by
  intro m
  induction m with
  | zero =>
    intro a S ha hS _ hdiff δ hδ
    rw [Nat.cast_zero, zero_mul] at hdiff
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · have ha2R : a ≤ 2 * R := (hS hy).1.trans (hS hy).2
      have ha_ge : R ≤ a := ha
      have h2Rc_ge : R ≤ 2 * R + c := by linarith
      have hle : φ a ≤ φ (2 * R + c) := hφ_mono ha_ge h2Rc_ge (by linarith)
      linarith [hdiff]
  | succ m ih =>
    intro a S ha hS hjump hdiff δ hδ
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hbdd : BddBelow S := ⟨a, fun y hy ↦ (hS hy).1⟩
    obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (by positivity : 0 < δ / 2))
    have hax : a ≤ x := (hS hxS).1
    let a' : ℝ := x + c
    have ha'_ge : R ≤ a' := by dsimp only [a']; linarith
    have hdiff' : φ (2 * R + c) - φ a' < (m : ℝ) * Δ₀ := by
      have hφ_ax : φ a ≤ φ x := hφ_mono ha (ha.trans hax) hax
      have hxj := hjump x hxS
      push_cast at hdiff
      dsimp only [a']
      linarith
    have hvol_S' := ih a' (S ∩ Set.Ici a') ha'_ge (fun y hy ↦ ⟨hy.2, (hS hy.1).2⟩)
      (fun y hy ↦ hjump y hy.1) hdiff' (δ / 2) (by positivity)
    have hcov : S ⊆ Set.Icc (x - δ / 2) a' ∪ (S ∩ Set.Ici a') := fun y hy ↦
      (lt_or_ge y a').imp (fun hlt ↦ ⟨by linarith [csInf_le hbdd hy], hlt.le⟩)
        (fun hge ↦ ⟨hy, hge⟩)
    calc volume S
        ≤ volume (Set.Icc (x - δ / 2) a') + volume (S ∩ Set.Ici a') :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ / 2 + c) + ENNReal.ofReal (δ / 2 + (m : ℝ) * c) := by
          rw [Real.volume_Icc, show a' - (x - δ / 2) = δ / 2 + c by dsimp only [a']; ring]
          exact add_le_add le_rfl hvol_S'
      _ = ENNReal.ofReal ((δ / 2 + c) + (δ / 2 + (m : ℝ) * c)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (δ + ((m + 1 : ℕ) : ℝ) * c) := by
          congr 1; push_cast; ring

private lemma logMeasure_mono_volume {S : Set ℝ} {R : ℝ} (hR : 2 ≤ R)
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Ici R) :
    logMeasure S ≤ ENNReal.ofReal R⁻¹ * volume S := by
  have hS_sub2 : S ⊆ Set.Ici (2 : ℝ) := fun r hr ↦ hR.trans (hS_sub hr)
  rw [logMeasure_def, withDensity_apply _ hS_meas, Measure.restrict_restrict hS_meas,
    Set.inter_eq_left.mpr hS_sub2]
  calc ∫⁻ r in S, ENNReal.ofReal r⁻¹
      ≤ ∫⁻ r in S, ENNReal.ofReal R⁻¹ := by
        refine setLIntegral_mono' hS_meas fun r hr ↦ ?_
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (hS_sub hr))
    _ = ENNReal.ofReal R⁻¹ * volume S := by rw [setLIntegral_const]

/-- **Halburd–Korhonen–Tohge hyper-order shift lemma** (`c > 0`, explicit upper bound `ρ₂ < 1`):
if `T : ℝ → ℝ` is monotone and nonnegative on `[r₀, ∞)` with `logHyperOrder T ≤ ENNReal.ofReal ρ₂`
(`0 ≤ ρ₂ < 1`), `0 < σ < 1 - ρ₂`, and `0 < c`, then there exists a measurable set `E` of finite
logarithmic measure such that for every `ε > 0`, eventually `|T (r + c) - T r| ≤ ε * (T r / r ^ σ)`
for `r ∉ E`. -/
theorem exists_hasFiniteLogMeasure_shift_sub_le {r₀ : ℝ} {T : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Set.Ici r₀)) (hT_nn : ∀ r ≥ r₀, 0 ≤ T r)
    {ρ₂ : ℝ} (hρ₂nn : 0 ≤ ρ₂)
    (hT_ord : logHyperOrder T ≤ ENNReal.ofReal ρ₂)
    {σ : ℝ} (hσpos : 0 < σ) (hσlt : σ < 1 - ρ₂) {c : ℝ} (hc : 0 < c) :
    ∃ E : Set ℝ, MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |T (r + c) - T r| ≤ ε * (T r / r ^ σ) := by
  by_cases hzero : ∀ r ≥ r₀, T r = 0
  · refine ⟨∅, MeasurableSet.empty, hasFiniteLogMeasure_empty, fun ε _ ↦
      Filter.eventually_atTop.mpr ⟨r₀, fun r hr _ ↦ ?_⟩⟩
    rw [hzero (r + c) (by linarith), hzero r hr, sub_self, abs_zero, zero_div, mul_zero]
  push Not at hzero
  obtain ⟨r₁, hr₁, hTr₁_ne⟩ := hzero
  have hTr₁_pos : 0 < T r₁ := lt_of_le_of_ne (hT_nn r₁ hr₁) hTr₁_ne.symm
  let ρ' : ℝ := (ρ₂ + (1 - σ)) / 2
  have hρ'_gt : ρ₂ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := hρ₂nn.trans_lt hρ'_gt
  have hα_pos : 0 < 1 - (ρ' + σ) := by dsimp only [ρ']; linarith
  have hord_ev : ∀ᶠ r in Filter.atTop, Real.posLog (Real.posLog (T r)) ≤ ρ' * Real.log r :=
    (logHyperOrder_le_ofReal_iff hρ₂nn).mp hT_ord ρ' hρ'_gt
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hord_ev
  let R₂ : ℝ := max (max r₁ 2) (max R₁ (2 * c))
  have hR₂_r₁ : r₁ ≤ R₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₂_r₀ : r₀ ≤ R₂ := hr₁.trans hR₂_r₁
  have hR₂_2 : 2 ≤ R₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₂_R₁ : R₁ ≤ R₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₂_2c : 2 * c ≤ R₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT_pos : ∀ r ≥ R₂, 0 < T r := fun r hr ↦
    lt_of_lt_of_le hTr₁_pos (hT_mono hr₁ (hR₂_r₀.trans hr) (hR₂_r₁.trans hr))
  have hlogT_le : ∀ r ≥ R₂, Real.log (T r) ≤ r ^ ρ' := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have h1 : Real.log (T r) ≤ Real.posLog (T r) := le_max_right 0 _
    have h2 : Real.posLog (T r) ≤ Real.exp (Real.posLog (Real.posLog (T r))) := le_exp_posLog _
    have h3 : Real.exp (Real.posLog (Real.posLog (T r))) ≤ r ^ ρ' := by
      calc Real.exp (Real.posLog (Real.posLog (T r)))
          ≤ Real.exp (ρ' * Real.log r) := Real.exp_le_exp.mpr (hR₁ r (hR₂_R₁.trans hr))
        _ = Real.exp (Real.log r * ρ') := by rw [mul_comm]
        _ = r ^ ρ' := (Real.rpow_def_of_pos hr_pos ρ').symm
    exact h1.trans (h2.trans h3)
  let T_ext : ℝ → ℝ := fun r ↦ T (max r r₀)
  have hT_ext_mono : Monotone T_ext := fun x y hxy ↦
    hT_mono (le_max_right _ _) (le_max_right _ _) (max_le_max_right r₀ hxy)
  have hT_ext_meas : Measurable T_ext := hT_ext_mono.measurable
  let E_n : ℕ → Set ℝ := fun n ↦
    {r ∈ Set.Ici R₂ | (1 : ℝ) / ((n : ℝ) + 1) * (T r / r ^ σ) < T (r + c) - T r}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_n n) := fun n ↦ by
    have hEq : E_n n = Set.Ici R₂ ∩ {r : ℝ |
        (1 : ℝ) / ((n : ℝ) + 1) * (T_ext r / r ^ σ) < T_ext (r + c) - T_ext r} := by
      ext r
      simp only [E_n, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici]
      refine and_congr_right fun hr ↦ ?_
      have hr₀ : r₀ ≤ r := hR₂_r₀.trans hr
      have hrc₀ : r₀ ≤ r + c := by linarith
      simp only [T_ext, max_eq_left hr₀, max_eq_left hrc₀]
    rw [hEq]
    exact measurableSet_Ici.inter (measurableSet_lt
      (measurable_const.mul (hT_ext_meas.div (measurable_id.pow_const σ)))
      ((hT_ext_meas.comp (measurable_id.add_const c)).sub hT_ext_meas))
  have hE_fin : ∀ n : ℕ, HasFiniteLogMeasure (E_n n) := fun n ↦ by
    let η : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    let φ : ℝ → ℝ := fun r ↦ Real.log (T r)
    have hφ_mono : MonotoneOn φ (Set.Ici R₂) := fun x hx y hy hxy ↦
      Real.log_le_log (hT_pos x hx) (hT_mono (hR₂_r₀.trans hx) (hR₂_r₀.trans hy) hxy)
    let C_R₂ : ℝ := max 0 (-φ R₂)
    have hC_R₂_nn : 0 ≤ C_R₂ := le_max_left 0 _
    let blk : ℕ → Set ℝ := fun k ↦ E_n n ∩ Set.Ico ((2 : ℝ) ^ k * R₂) ((2 : ℝ) ^ (k + 1) * R₂)
    have hblk_meas : ∀ k : ℕ, MeasurableSet (blk k) := fun k ↦
      (hE_meas n).inter measurableSet_Ico
    have hE_eq_union : E_n n = ⋃ k : ℕ, blk k := by
      ext r
      simp only [blk, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
      refine ⟨fun hr ↦ ?_, fun ⟨_, hr, _⟩ ↦ hr⟩
      have hrR₂ : R₂ ≤ r := hr.1
      have hratio : 1 ≤ r / R₂ := (one_le_div (by linarith)).mpr hrR₂
      have hlog_nn : 0 ≤ Real.log (r / R₂) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hratio) (Real.log_pos (by norm_num)).le
      let k : ℕ := Nat.floor (Real.log (r / R₂) / Real.log 2)
      have hk_le : (k : ℝ) ≤ Real.log (r / R₂) / Real.log 2 := Nat.floor_le hlog_nn
      have hlt_k : Real.log (r / R₂) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2k_le : (2 : ℝ) ^ k ≤ r / R₂ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        calc Real.exp (Real.log 2 * (k : ℝ))
            ≤ Real.exp (Real.log (r / R₂)) := Real.exp_le_exp.mpr
              (by rw [mul_comm]; exact (le_div_iff₀ hlog2_pos).mp hk_le)
          _ = r / R₂ := Real.exp_log (by linarith)
      have hlt_2k : r / R₂ < (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        calc r / R₂ = Real.exp (Real.log (r / R₂)) := (Real.exp_log (by linarith)).symm
          _ < Real.exp (Real.log 2 * ((k + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.mpr (by
              push_cast; rw [mul_comm]; exact (div_lt_iff₀ hlog2_pos).mp hlt_k)
      exact ⟨k, hr, (le_div_iff₀ (by linarith)).mp h2k_le, (div_lt_iff₀ (by linarith)).mp hlt_2k⟩
    let α : ℝ := 1 - (ρ' + σ)
    let C₁ : ℝ := 2 * 3 ^ ρ' * 2 ^ σ / η * c
    let C₂ : ℝ := 2 * C_R₂ * 2 ^ σ / η * c
    have hC₁_nn : 0 ≤ C₁ := by positivity
    have hC₂_nn : 0 ≤ C₂ := by positivity
    let b : ℕ → ℝ := fun k ↦
      C₁ * R₂ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k +
        C₂ * R₂ ^ (σ - 1) * ((2 : ℝ) ^ (σ - 1)) ^ k +
        c * R₂⁻¹ * (2⁻¹ : ℝ) ^ k
    have hb_sum : Summable b := by
      have h2α : ‖(2 : ℝ) ^ (-α)‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have h2σ : ‖(2 : ℝ) ^ (σ - 1)‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα_pos, hρ'_pos])
      have h2inv : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
      exact (((summable_geometric_of_norm_lt_one h2α).mul_left _).add
        ((summable_geometric_of_norm_lt_one h2σ).mul_left _)).add
        ((summable_geometric_of_norm_lt_one h2inv).mul_left _)
    rw [hE_eq_union]
    refine HasFiniteLogMeasure.iUnion_of_summable hb_sum fun k ↦ ?_
    let R : ℝ := (2 : ℝ) ^ k * R₂
    have hR_ge_R₂ : R₂ ≤ R := by
      calc R₂ = 1 * R₂ := (one_mul R₂).symm
        _ ≤ (2 : ℝ) ^ k * R₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith)
    have hR_ge2 : 2 ≤ R := hR₂_2.trans hR_ge_R₂
    have hR_pos : 0 < R := by linarith
    let δ₀ : ℝ := η / (2 * R) ^ σ
    let Δ₀ : ℝ := η / (2 * (2 * R) ^ σ)
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_le1 : δ₀ ≤ 1 := div_le_one_of_le₀
      (hη_le1.trans (Real.one_le_rpow (by linarith) hσpos.le)) (by positivity)
    have hΔ₀_pos : 0 < Δ₀ := by positivity
    have hjump : ∀ x ∈ blk k, φ x + Δ₀ < φ (x + c) := fun x hx ↦ by
      have hxR₂ : R₂ ≤ x := hx.1.1
      have hx_pos : 0 < x := by linarith
      have hx_le_2R : x ≤ 2 * R := by
        have hxlt : x < (2 : ℝ) ^ (k + 1) * R₂ := hx.2.2
        have heq : (2 : ℝ) ^ (k + 1) * R₂ = 2 * R := by dsimp only [R]; rw [pow_succ']; ring
        linarith
      have hTx_pos : 0 < T x := hT_pos x hxR₂
      have hTxc_pos : 0 < T (x + c) := hT_pos (x + c) (by linarith)
      have hratio : 1 + δ₀ < T (x + c) / T x := by
        have h1 : η * (T x / x ^ σ) < T (x + c) - T x := hx.1.2
        have h2 : δ₀ ≤ η / x ^ σ := div_le_div_of_nonneg_left hη_pos.le (by positivity)
          (Real.rpow_le_rpow hx_pos.le hx_le_2R hσpos.le)
        have h3 : δ₀ * T x < T (x + c) - T x := by
          calc δ₀ * T x ≤ (η / x ^ σ) * T x := mul_le_mul_of_nonneg_right h2 hTx_pos.le
            _ = η * (T x / x ^ σ) := by ring
            _ < T (x + c) - T x := h1
        rw [lt_div_iff₀ hTx_pos]
        linarith
      have hlog_lo : Δ₀ ≤ Real.log (1 + δ₀) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + δ₀)
        have h2 : 1 - (1 + δ₀)⁻¹ = δ₀ / (1 + δ₀) := by field_simp; ring
        have h3 : Δ₀ ≤ δ₀ / (1 + δ₀) := by
          have h1d : 0 < 1 + δ₀ := by linarith
          have h2_le : 1 + δ₀ ≤ 2 := by linarith
          have hpow_pos : 0 < (2 * R) ^ σ := by positivity
          have hmul_pos : 0 < (2 * R) ^ σ * (1 + δ₀) := mul_pos hpow_pos h1d
          have hmul_le : (2 * R) ^ σ * (1 + δ₀) ≤ 2 * (2 * R) ^ σ := by nlinarith
          have hdiv := div_le_div_of_nonneg_left hη_pos.le hmul_pos hmul_le
          dsimp only [Δ₀, δ₀]
          calc η / (2 * (2 * R) ^ σ)
              ≤ η / ((2 * R) ^ σ * (1 + δ₀)) := hdiv
            _ = η / (2 * R) ^ σ / (1 + δ₀) := (div_div _ _ _).symm
        linarith
      have hlog_div : Real.log (1 + δ₀) < φ (x + c) - φ x := by
        rw [show φ (x + c) - φ x = Real.log (T (x + c) / T x) from
          (Real.log_div hTxc_pos.ne' hTx_pos.ne').symm]
        exact Real.log_lt_log (by linarith) hratio
      linarith
    have hφ_top : φ (2 * R + c) - φ R ≤ (3 * R) ^ ρ' + C_R₂ := by
      have h1 : φ (2 * R + c) ≤ (2 * R + c) ^ ρ' := hlogT_le (2 * R + c) (by linarith)
      have h2 : (2 * R + c) ^ ρ' ≤ (3 * R) ^ ρ' :=
        Real.rpow_le_rpow (by linarith) (by linarith [hR₂_2c.trans hR_ge_R₂]) hρ'_pos.le
      have h3 : -φ R ≤ C_R₂ := by
        have hle : φ R₂ ≤ φ R := hφ_mono le_rfl hR_ge_R₂ hR_ge_R₂
        exact (neg_le_neg hle).trans (le_max_right 0 _)
      linarith
    let m : ℕ := Nat.floor (((3 * R) ^ ρ' + C_R₂) / Δ₀) + 1
    have hm_gt : φ (2 * R + c) - φ R < (m : ℝ) * Δ₀ := by
      have h1 : ((3 * R) ^ ρ' + C_R₂) / Δ₀ < (m : ℝ) := by
        dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
      exact hφ_top.trans_lt ((div_lt_iff₀ hΔ₀_pos).mp h1)
    have hvol_blk : volume (blk k) ≤ ENNReal.ofReal ((m : ℝ) * c) := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hblk_sub_Icc : blk k ⊆ Set.Icc R (2 * R) := fun x hx ↦ by
        have heq : (2 : ℝ) ^ (k + 1) * R₂ = 2 * R := by dsimp only [R]; rw [pow_succ']; ring
        exact ⟨hx.2.1, heq ▸ hx.2.2.le⟩
      have hstep_v := greedy_shift_volume_le hc
        (hφ_mono.mono (Set.Ici_subset_Ici.mpr hR_ge_R₂)) m R (blk k) le_rfl
        hblk_sub_Icc hjump hm_gt (δ : ℝ) hδ.gt
      rwa [add_comm (δ : ℝ), ENNReal.ofReal_add (by positivity) δ.coe_nonneg,
        ENNReal.ofReal_coe_nnreal] at hstep_v
    have hblk_sub : blk k ⊆ Set.Ici R := fun x hx ↦ hx.2.1
    have hm_le : (m : ℝ) * c ≤ (((3 * R) ^ ρ' + C_R₂) / Δ₀ + 1) * c := by
      have h1 : (m : ℝ) ≤ ((3 * R) ^ ρ' + C_R₂) / Δ₀ + 1 := by
        dsimp only [m]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ ((3 * R) ^ ρ' + C_R₂) / Δ₀)]
      exact mul_le_mul_of_nonneg_right h1 hc.le
    have hlog_blk : logMeasure (blk k) ≤ ENNReal.ofReal (b k) := by
      calc logMeasure (blk k)
          ≤ ENNReal.ofReal R⁻¹ * volume (blk k) :=
            logMeasure_mono_volume hR_ge2 (hblk_meas k) hblk_sub
        _ ≤ ENNReal.ofReal R⁻¹ * ENNReal.ofReal ((m : ℝ) * c) :=
            mul_le_mul_of_nonneg_left hvol_blk bot_le
        _ = ENNReal.ofReal (R⁻¹ * ((m : ℝ) * c)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (b k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv_le : R⁻¹ * ((m : ℝ) * c) ≤
                R⁻¹ * ((((3 * R) ^ ρ' + C_R₂) / Δ₀ + 1) * c) :=
              mul_le_mul_of_nonneg_left hm_le (by positivity)
            have hpow_R : R⁻¹ * ((3 * R) ^ ρ' / Δ₀ * c) =
                C₁ * R₂ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
              have h3R : (3 * R) ^ ρ' = 3 ^ ρ' * R ^ ρ' := Real.mul_rpow (by norm_num) hR_pos.le
              have h2R : (2 * R) ^ σ = 2 ^ σ * R ^ σ := Real.mul_rpow (by norm_num) hR_pos.le
              have hR_neg1 : R⁻¹ = R ^ (-1 : ℝ) := (Real.rpow_neg_one R).symm
              have hR_exp : R ^ (-1 : ℝ) * R ^ ρ' * R ^ σ = R ^ (-α) := by
                rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
                congr 1; dsimp only [α]; ring
              have hR_split : R ^ (-α) = R₂ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
                dsimp only [R]
                rw [Real.mul_rpow (by positivity) (by linarith),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  show (k : ℝ) * (-α) = (-α) * (k : ℝ) by ring,
                  Real.rpow_mul (by norm_num), Real.rpow_natCast]
                ring
              calc R⁻¹ * ((3 * R) ^ ρ' / Δ₀ * c)
                  = 2 * 3 ^ ρ' * 2 ^ σ / η * c * (R ^ (-1 : ℝ) * R ^ ρ' * R ^ σ) := by
                    dsimp only [Δ₀]
                    have h2_ne : (2 : ℝ) ^ σ ≠ 0 := by positivity
                    have hR_ne : R ^ σ ≠ 0 := by positivity
                    rw [h3R, h2R, hR_neg1]
                    field_simp [hη_pos.ne', h2_ne, hR_ne]
                _ = C₁ * R₂ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
                    rw [hR_exp, hR_split]; dsimp only [C₁]; ring
            have hpow_C : R⁻¹ * (C_R₂ / Δ₀ * c) =
                C₂ * R₂ ^ (σ - 1) * ((2 : ℝ) ^ (σ - 1)) ^ k := by
              have h2R : (2 * R) ^ σ = 2 ^ σ * R ^ σ := Real.mul_rpow (by norm_num) hR_pos.le
              have hR_neg1 : R⁻¹ = R ^ (-1 : ℝ) := (Real.rpow_neg_one R).symm
              have hR_exp : R ^ (-1 : ℝ) * R ^ σ = R ^ (σ - 1) := by
                rw [← Real.rpow_add hR_pos]; congr 1; ring
              have hR_split : R ^ (σ - 1) = R₂ ^ (σ - 1) * ((2 : ℝ) ^ (σ - 1)) ^ k := by
                dsimp only [R]
                rw [Real.mul_rpow (by positivity) (by linarith),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  show (k : ℝ) * (σ - 1) = (σ - 1) * (k : ℝ) by ring,
                  Real.rpow_mul (by norm_num), Real.rpow_natCast]
                ring
              calc R⁻¹ * (C_R₂ / Δ₀ * c)
                  = 2 * C_R₂ * 2 ^ σ / η * c * (R ^ (-1 : ℝ) * R ^ σ) := by
                    dsimp only [Δ₀]
                    have h2_ne : (2 : ℝ) ^ σ ≠ 0 := by positivity
                    have hR_ne : R ^ σ ≠ 0 := by positivity
                    rw [h2R, hR_neg1]
                    field_simp [hη_pos.ne', h2_ne, hR_ne]
                _ = C₂ * R₂ ^ (σ - 1) * ((2 : ℝ) ^ (σ - 1)) ^ k := by
                    rw [hR_exp, hR_split]; dsimp only [C₂]; ring
            have hpow_c : R⁻¹ * c = c * R₂⁻¹ * (2⁻¹ : ℝ) ^ k := by
              dsimp only [R]
              rw [mul_inv, ← inv_pow]; ring
            calc R⁻¹ * ((m : ℝ) * c)
                ≤ R⁻¹ * ((((3 * R) ^ ρ' + C_R₂) / Δ₀ + 1) * c) := hinv_le
              _ = R⁻¹ * ((3 * R) ^ ρ' / Δ₀ * c) + R⁻¹ * (C_R₂ / Δ₀ * c) + R⁻¹ * c := by ring
              _ = b k := by rw [hpow_R, hpow_C, hpow_c]
    exact hlog_blk
  obtain ⟨E', hE'_meas_imp, hE'_fin, hE'_diag⟩ := exists_hasFiniteLogMeasure_diagonal hE_fin
  refine ⟨E', hE'_meas_imp hE_meas, hE'_fin, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨R_n, hR_n⟩ := hE'_diag n
  refine Filter.eventually_atTop.mpr ⟨max R₂ R_n, fun r hr hrE' ↦ ?_⟩
  have hrR₂ : R₂ ≤ r := (le_max_left _ _).trans hr
  have hrR_n : R_n ≤ r := (le_max_right _ _).trans hr
  have hr_not_En : r ∉ E_n n := fun hmem ↦ hrE' (hR_n r hrR_n hmem)
  have hdiff_le : T (r + c) - T r ≤ (1 : ℝ) / ((n : ℝ) + 1) * (T r / r ^ σ) := by
    by_contra hlt
    exact hr_not_En ⟨hrR₂, lt_of_not_ge hlt⟩
  have hr_pos : 0 < r := by linarith
  have hTr_nonneg : 0 ≤ T r := hT_nn r (hR₂_r₀.trans hrR₂)
  have hdiff_nonneg : 0 ≤ T (r + c) - T r :=
    sub_nonneg.mpr (hT_mono (hR₂_r₀.trans hrR₂) (hR₂_r₀.trans (by linarith)) (by linarith))
  rw [abs_of_nonneg hdiff_nonneg]
  have hdiv_nn : 0 ≤ T r / r ^ σ := div_nonneg hTr_nonneg (Real.rpow_pos_of_pos hr_pos σ).le
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) * (T r / r ^ σ) ≤ ε * (T r / r ^ σ) :=
    mul_le_mul_of_nonneg_right hn.le hdiv_nn
  exact hdiff_le.trans h1

/-- **Halburd–Korhonen–Tohge hyper-order shift lemma** for arbitrary `c : ℝ` (positive, zero,
or negative), obtained via `HasFiniteLogMeasure.preimage_add_const` when `c < 0`. -/
theorem exists_hasFiniteLogMeasure_shift_sub_le_real {r₀ : ℝ} {T : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Set.Ici r₀)) (hT_nn : ∀ r ≥ r₀, 0 ≤ T r)
    {ρ₂ : ℝ} (hρ₂nn : 0 ≤ ρ₂)
    (hT_ord : logHyperOrder T ≤ ENNReal.ofReal ρ₂)
    {σ : ℝ} (hσpos : 0 < σ) (hσlt : σ < 1 - ρ₂) (c : ℝ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |T (r + c) - T r| ≤ ε * (T r / r ^ σ) := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · let d : ℝ := -c
    have hd_pos : 0 < d := neg_pos.mpr hc_neg
    obtain ⟨E₀, hE₀_meas, hE₀_fin, hE₀_ev⟩ := exists_hasFiniteLogMeasure_shift_sub_le
      hT_mono hT_nn hρ₂nn hT_ord hσpos hσlt hd_pos
    refine ⟨(fun r : ℝ ↦ r + c) ⁻¹' E₀, (measurable_id.add_const c) hE₀_meas,
      hE₀_fin.preimage_add_const c, fun ε hε ↦ ?_⟩
    let ε' : ℝ := ε / 2 ^ σ
    have hε'_pos : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (hE₀_ev ε' hε'_pos)
    refine Filter.eventually_atTop.mpr ⟨max (max r₀ 0 + d) (max (U + d) (2 * d)), fun r hr hrE ↦ ?_⟩
    have hr_ge_U : U ≤ r + c := by
      have : U + d ≤ r := le_trans (le_max_left _ _) ((le_max_right _ _).trans hr)
      dsimp only [d] at this; linarith
    have hr_ge_r₀ : r₀ ≤ r + c := by
      have : max r₀ 0 + d ≤ r := (le_max_left _ _).trans hr
      dsimp only [d] at this; linarith [le_max_left r₀ 0]
    have h2d : 2 * d ≤ r := le_trans (le_max_right _ _) ((le_max_right _ _).trans hr)
    have hrc_pos : 0 < r + c := by dsimp only [d] at h2d; linarith
    have hr_le_2rc : r ≤ 2 * (r + c) := by dsimp only [d] at h2d; linarith
    have hu_not : r + c ∉ E₀ := hrE
    have hbound := hU (r + c) hr_ge_U hu_not
    rw [show r + c + d = r by dsimp only [d]; ring, abs_sub_comm] at hbound
    have hT_le : T (r + c) ≤ T r :=
      hT_mono hr_ge_r₀ (hr_ge_r₀.trans (by linarith)) (by linarith)
    have hT_nn' : 0 ≤ T (r + c) := hT_nn (r + c) hr_ge_r₀
    have hrpow_le : r ^ σ ≤ 2 ^ σ * (r + c) ^ σ := by
      calc r ^ σ ≤ (2 * (r + c)) ^ σ := Real.rpow_le_rpow (by linarith) hr_le_2rc hσpos.le
        _ = 2 ^ σ * (r + c) ^ σ := Real.mul_rpow (by norm_num) hrc_pos.le
    have hdiv_le : T (r + c) / (r + c) ^ σ ≤ 2 ^ σ * (T r / r ^ σ) := by
      have h1 : T (r + c) / (r + c) ^ σ ≤ T r / (r + c) ^ σ :=
        div_le_div_of_nonneg_right hT_le (by positivity)
      have h2 : ((r + c) ^ σ)⁻¹ ≤ 2 ^ σ * (r ^ σ)⁻¹ := by
        have hrpow_pos : 0 < r ^ σ := Real.rpow_pos_of_pos (by linarith) σ
        have hrcpow_pos : 0 < (r + c) ^ σ := Real.rpow_pos_of_pos hrc_pos σ
        rw [← div_eq_mul_inv, le_div_iff₀ hrpow_pos]
        calc ((r + c) ^ σ)⁻¹ * r ^ σ = r ^ σ / (r + c) ^ σ := inv_mul_eq_div _ _
          _ ≤ 2 ^ σ := (div_le_iff₀ hrcpow_pos).mpr hrpow_le
      calc T (r + c) / (r + c) ^ σ ≤ T r / (r + c) ^ σ := h1
        _ = T r * ((r + c) ^ σ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ T r * (2 ^ σ * (r ^ σ)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (hT_nn'.trans hT_le)
        _ = 2 ^ σ * (T r / r ^ σ) := by rw [div_eq_mul_inv]; ring
    calc |T (r + c) - T r| ≤ ε' * (T (r + c) / (r + c) ^ σ) := hbound
      _ ≤ ε' * (2 ^ σ * (T r / r ^ σ)) := mul_le_mul_of_nonneg_left hdiv_le hε'_pos.le
      _ = ε * (T r / r ^ σ) := by dsimp only [ε']; field_simp
  · refine ⟨∅, MeasurableSet.empty, hasFiniteLogMeasure_empty, fun ε hε ↦
      Filter.eventually_atTop.mpr ⟨max r₀ 1, fun r hr _ ↦ ?_⟩⟩
    have hT_nn' : 0 ≤ T r := hT_nn r ((le_max_left _ _).trans hr)
    have hr_pos : 0 < r := by linarith [le_max_right r₀ 1]
    simp only [add_zero, sub_self, abs_zero]
    positivity
  · exact exists_hasFiniteLogMeasure_shift_sub_le hT_mono hT_nn hρ₂nn hT_ord hσpos hσlt
      hc_pos

/-- **Halburd–Korhonen–Tohge hyper-order shift lemma** under the direct `ℝ≥0∞` hypothesis
`logHyperOrder T < 1` and `ENNReal.ofReal σ < 1 - logHyperOrder T`, for any real shift `c`. -/
theorem exists_hasFiniteLogMeasure_shift_sub_le_of_lt_one {r₀ : ℝ} {T : ℝ → ℝ}
    (hT_mono : MonotoneOn T (Set.Ici r₀)) (hT_nn : ∀ r ≥ r₀, 0 ≤ T r)
    (hT_ord : logHyperOrder T < 1) {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : ENNReal.ofReal σ < 1 - logHyperOrder T) (c : ℝ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |T (r + c) - T r| ≤ ε * (T r / r ^ σ) := by
  have hne_top : logHyperOrder T ≠ ⊤ := hT_ord.ne_top
  let ρ₂ : ℝ := (logHyperOrder T).toReal
  have hρ₂_nn : 0 ≤ ρ₂ := ENNReal.toReal_nonneg
  have hρ₂_eq : ENNReal.ofReal ρ₂ = logHyperOrder T := ENNReal.ofReal_toReal hne_top
  have hρ₂_lt : ρ₂ < 1 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one, hρ₂_eq]
    exact hT_ord
  have hσ_lt' : σ < 1 - ρ₂ := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hρ₂_lt),
      ENNReal.ofReal_sub 1 hρ₂_nn, ENNReal.ofReal_one, hρ₂_eq]
    exact hσlt
  exact exists_hasFiniteLogMeasure_shift_sub_le_real hT_mono hT_nn hρ₂_nn hρ₂_eq.ge
    hσpos hσ_lt' c

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma logHyperOrder_eq_zero_of_tendsto {T : ℝ → ℝ}
    (htend : Filter.Tendsto
      (fun r : ℝ ↦ Real.posLog (Real.posLog (T r)) / Real.log r) Filter.atTop (𝓝 0)) :
    logHyperOrder T = 0 := by
  rw [logHyperOrder_def]
  have htend_e : Filter.Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (T r)) / Real.log r))
      Filter.atTop (𝓝 0) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact htend_e.limsup_eq

/-- Non-vacuity witness (`logHyperOrder = 0`): the identity function `id : ℝ → ℝ` has
logarithmic hyper-order `0`. -/
theorem logHyperOrder_id_eq_zero : logHyperOrder (fun r : ℝ ↦ r) = 0 := by
  refine logHyperOrder_eq_zero_of_tendsto ?_
  have h_le : ∀ᶠ r in Filter.atTop,
      Real.posLog (Real.posLog r) / Real.log r ≤ 2 / Real.sqrt (Real.log r) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with r hr
    have hlogr_ge : Real.exp 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hr
    have hr1 : 1 ≤ r := by
      calc (1 : ℝ) ≤ Real.exp (Real.exp 1) := Real.one_le_exp (Real.exp_pos 1).le
        _ ≤ r := hr
    have hlogr_pos : 0 < Real.log r := lt_of_lt_of_le (Real.exp_pos 1) hlogr_ge
    have hpos1 : Real.posLog r = Real.log r :=
      Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hr1)
    have hpos2 : Real.posLog (Real.log r) = Real.log (Real.log r) :=
      Real.posLog_eq_log (by
        rw [abs_of_nonneg hlogr_pos.le]
        linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_sqrt : Real.log (Real.log r) ≤ 2 * Real.sqrt (Real.log r) := by
      have h1 : Real.log (Real.log r) = 2 * Real.log (Real.sqrt (Real.log r)) := by
        have hpow := Real.log_pow (Real.sqrt (Real.log r)) 2
        rw [Real.sq_sqrt hlogr_pos.le] at hpow
        push_cast at hpow
        exact hpow
      have h2 : Real.log (Real.sqrt (Real.log r)) ≤ Real.sqrt (Real.log r) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogr_pos)
      linarith
    rw [hpos1, hpos2]
    have hdiv : 2 * Real.sqrt (Real.log r) / Real.log r = 2 / Real.sqrt (Real.log r) := by
      have hsq : Real.sqrt (Real.log r) * Real.sqrt (Real.log r) = Real.log r :=
        Real.mul_self_sqrt hlogr_pos.le
      have hsqrt_ne : Real.sqrt (Real.log r) ≠ 0 := (Real.sqrt_pos.mpr hlogr_pos).ne'
      calc 2 * Real.sqrt (Real.log r) / Real.log r
          = 2 * Real.sqrt (Real.log r) / (Real.sqrt (Real.log r) * Real.sqrt (Real.log r)) := by
            rw [hsq]
        _ = 2 / Real.sqrt (Real.log r) := by field_simp
    exact (div_le_div_of_nonneg_right hlog_sqrt hlogr_pos.le).trans_eq hdiv
  have h_nn : ∀ᶠ r in Filter.atTop,
      0 ≤ Real.posLog (Real.posLog r) / Real.log r := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
    exact div_nonneg Real.posLog_nonneg (Real.log_pos hr).le
  have htend_rhs : Filter.Tendsto (fun r : ℝ ↦ 2 / Real.sqrt (Real.log r))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs h_nn h_le

/-- Non-vacuity witness (`logHyperOrder = 0`): `fun r ↦ Real.exp ((Real.log r) ^ 2)` has
logarithmic hyper-order `0`. -/
theorem logHyperOrder_exp_log_sq_eq_zero :
    logHyperOrder (fun r : ℝ ↦ Real.exp ((Real.log r) ^ 2)) = 0 := by
  refine logHyperOrder_eq_zero_of_tendsto ?_
  have h_le : ∀ᶠ r in Filter.atTop,
      Real.posLog (Real.posLog (Real.exp ((Real.log r) ^ 2))) / Real.log r ≤
        4 / Real.sqrt (Real.log r) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with r hr
    have hlogr_ge : Real.exp 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hr
    have hlogr_pos : 0 < Real.log r := lt_of_lt_of_le (Real.exp_pos 1) hlogr_ge
    have hsq_ge : 1 ≤ (Real.log r) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log r := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hpos1 : Real.posLog (Real.exp ((Real.log r) ^ 2)) = (Real.log r) ^ 2 := by
      rw [Real.posLog_eq_log (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.one_le_exp (by positivity)), Real.log_exp]
    have hpos2 : Real.posLog ((Real.log r) ^ 2) = 2 * Real.log (Real.log r) := by
      rw [Real.posLog_eq_log (by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_ge),
        Real.log_pow]; norm_num
    have hlog_sqrt : Real.log (Real.log r) ≤ 2 * Real.sqrt (Real.log r) := by
      have h1 : Real.log (Real.log r) = 2 * Real.log (Real.sqrt (Real.log r)) := by
        have hpow := Real.log_pow (Real.sqrt (Real.log r)) 2
        rw [Real.sq_sqrt hlogr_pos.le] at hpow
        push_cast at hpow
        exact hpow
      have h2 : Real.log (Real.sqrt (Real.log r)) ≤ Real.sqrt (Real.log r) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogr_pos)
      linarith
    rw [hpos1, hpos2]
    have hdiv : 4 * Real.sqrt (Real.log r) / Real.log r = 4 / Real.sqrt (Real.log r) := by
      have hsq : Real.sqrt (Real.log r) * Real.sqrt (Real.log r) = Real.log r :=
        Real.mul_self_sqrt hlogr_pos.le
      have hsqrt_ne : Real.sqrt (Real.log r) ≠ 0 := (Real.sqrt_pos.mpr hlogr_pos).ne'
      calc 4 * Real.sqrt (Real.log r) / Real.log r
          = 4 * Real.sqrt (Real.log r) / (Real.sqrt (Real.log r) * Real.sqrt (Real.log r)) := by
            rw [hsq]
        _ = 4 / Real.sqrt (Real.log r) := by field_simp
    exact (div_le_div_of_nonneg_right (by linarith) hlogr_pos.le).trans_eq hdiv
  have h_nn : ∀ᶠ r in Filter.atTop,
      0 ≤ Real.posLog (Real.posLog (Real.exp ((Real.log r) ^ 2))) / Real.log r := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
    exact div_nonneg Real.posLog_nonneg (Real.log_pos hr).le
  have htend_rhs : Filter.Tendsto (fun r : ℝ ↦ 4 / Real.sqrt (Real.log r))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs h_nn h_le

/-- Exact hyper-order evaluation for `fun r ↦ Real.exp (r ^ α)` (`α > 0`):
`logHyperOrder (fun r ↦ Real.exp (r ^ α)) = ENNReal.ofReal α`. -/
theorem logHyperOrder_exp_rpow_eq {α : ℝ} (hα : 0 < α) :
    logHyperOrder (fun r : ℝ ↦ Real.exp (r ^ α)) = ENNReal.ofReal α := by
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ Real.posLog (Real.posLog (Real.exp (r ^ α))) / Real.log r)
      Filter.atTop (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := by linarith
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_pos hr).ne'
    have hrpow_ge1 : 1 ≤ r ^ α := Real.one_le_rpow hr.le hα.le
    have hpos1 : Real.posLog (Real.exp (r ^ α)) = r ^ α := by
      rw [Real.posLog_eq_log (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.one_le_exp (by positivity)), Real.log_exp]
    have hpos2 : Real.posLog (r ^ α) = α * Real.log r := by
      rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hrpow_ge1),
        Real.log_rpow hr_pos]
    rw [hpos1, hpos2, mul_div_cancel_right₀ _ hlogr_ne]
  rw [logHyperOrder_def]
  have htend_e : Filter.Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (Real.exp (r ^ α))) / Real.log r))
      Filter.atTop (𝓝 (ENNReal.ofReal α)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
  exact htend_e.limsup_eq

/-- Non-vacuity witness for `exists_hasFiniteLogMeasure_shift_sub_le`:
`T r = Real.exp (Real.sqrt r)` satisfies `logHyperOrder T = ENNReal.ofReal (1 / 2) < 1`, so for
any `0 < σ < 1 / 2` and any `c : ℝ`, the shift difference `|T (r + c) - T r|` is
`o(T r / r ^ σ)` outside a set of finite logarithmic measure. -/
theorem hasFiniteLogMeasure_shift_exp_sqrt_witness {σ : ℝ} (hσpos : 0 < σ)
    (hσlt : σ < 1 / 2) (c : ℝ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |Real.exp (Real.sqrt (r + c)) - Real.exp (Real.sqrt r)| ≤
          ε * (Real.exp (Real.sqrt r) / r ^ σ) := by
  have hmono : MonotoneOn (fun r : ℝ ↦ Real.exp (Real.sqrt r)) (Set.Ici 0) :=
    fun x _ y _ hxy ↦ Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hxy)
  have hnn : ∀ r ≥ (0 : ℝ), 0 ≤ Real.exp (Real.sqrt r) := fun _ _ ↦ (Real.exp_pos _).le
  have hord : logHyperOrder (fun r : ℝ ↦ Real.exp (Real.sqrt r)) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : (fun r : ℝ ↦ Real.exp (Real.sqrt r)) = fun r : ℝ ↦ Real.exp (r ^ (1 / 2 : ℝ)) := by
      ext r; rw [Real.sqrt_eq_rpow]
    rw [heq, logHyperOrder_exp_rpow_eq (by norm_num)]
  exact exists_hasFiniteLogMeasure_shift_sub_le_real hmono hnn (by norm_num) hord
    hσpos (by linarith) c

/-- Non-vacuity witness for the Cherry–Ye logarithmic Borel lemma: `T r = Real.exp r` satisfies
every hypothesis on `[1, ∞)` for any `ε > 0`. -/
theorem hasFiniteLogMeasure_cherry_ye_exp_witness {ε : ℝ} (hε : 0 < ε) :
    let E : Set ℝ :=
      {r ∈ Set.Ici 1 |
        Real.exp 1 * Real.exp r < Real.exp (r * (1 + (Real.log (Real.exp r)) ^ (-(1 + ε))))}
    MeasurableSet E ∧ HasFiniteLogMeasure E :=
  exists_hasFiniteLogMeasure_cherry_ye (by norm_num)
    (fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr hxy) (fun _ hr ↦ Real.exp_le_exp.mpr hr) hε

/-- Sharpness witness for `logHyperOrder = 1`: `Real.exp` has `logHyperOrder Real.exp = 1`. -/
theorem logHyperOrder_exp_eq_one : logHyperOrder Real.exp = 1 := by
  have heq : Real.exp = fun r : ℝ ↦ Real.exp (r ^ (1 : ℝ)) := by ext r; simp
  rw [heq, logHyperOrder_exp_rpow_eq zero_lt_one, ENNReal.ofReal_one]

/-- Sharpness counterexample at hyper-order `1`: for `T r = Real.exp r` (`logHyperOrder T = 1`)
and shift `c = 1`, `|T (r + 1) - T r| = (exp 1 - 1) * exp r` cannot be bounded by
`ε * (exp r / r ^ σ)` for any `σ ≥ 0` on any unbounded set, hence not outside any set of finite
logarithmic measure. -/
theorem not_exists_hasFiniteLogMeasure_shift_exp {σ : ℝ} (hσ : 0 ≤ σ) :
    ¬ ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |Real.exp (r + 1) - Real.exp r| ≤ ε * (Real.exp r / r ^ σ) := by
  rintro ⟨E, hE_fin, hEv⟩
  let ε : ℝ := (Real.exp 1 - 1) / 2
  have hε_pos : 0 < ε := by
    have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    dsimp only [ε]; linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hEv ε hε_pos)
  obtain ⟨r, hr_not, hr_mem⟩ :=
    (hE_fin.frequently_notMem.and_eventually (Filter.eventually_ge_atTop (max R₀ 1))).exists
  have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr_mem
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr_mem
  have hbound := hR₀ r hrR₀ hr_not
  have hrpow_ge1 : 1 ≤ r ^ σ := Real.one_le_rpow hr1 hσ
  have hexp_pos : 0 < Real.exp r := Real.exp_pos r
  have hdiff : |Real.exp (r + 1) - Real.exp r| = (Real.exp 1 - 1) * Real.exp r := by
    rw [Real.exp_add,
      show Real.exp r * Real.exp 1 - Real.exp r = (Real.exp 1 - 1) * Real.exp r by ring,
      abs_of_pos (mul_pos (by linarith [Real.add_one_lt_exp (one_ne_zero)]) hexp_pos)]
  have hrhs_le : ε * (Real.exp r / r ^ σ) ≤ ε * Real.exp r :=
    mul_le_mul_of_nonneg_left (div_le_self hexp_pos.le hrpow_ge1) hε_pos.le
  have hlt : ε * Real.exp r < (Real.exp 1 - 1) * Real.exp r := by
    have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    dsimp only [ε]
    nlinarith [hexp_pos]
  linarith [hbound, hdiff, hrhs_le, hlt]

/-- Sharpness witness above hyper-order `1`: `fun r ↦ Real.exp (Real.exp r)` has
`logHyperOrder = ⊤`. -/
theorem logHyperOrder_exp_exp_eq_top :
    logHyperOrder (fun r : ℝ ↦ Real.exp (Real.exp r)) = ⊤ := by
  rw [logHyperOrder_def]
  by_contra hne
  let L : ℝ≥0∞ := Filter.limsup (fun r : ℝ ↦
    ENNReal.ofReal (Real.posLog (Real.posLog (Real.exp (Real.exp r))) / Real.log r))
    Filter.atTop
  change L ≠ ⊤ at hne
  let c : NNReal := L.toNNReal + 1
  have hlt : L < (c : ℝ≥0∞) := by
    conv_lhs => rw [← ENNReal.coe_toNNReal hne]
    exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
  have hnot : ¬ (c : ℝ≥0∞) ≤ L := not_le_of_gt hlt
  apply hnot
  refine le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
  let K : ℝ := max (c : ℝ) 1
  filter_upwards [Filter.eventually_ge_atTop (16 * K ^ 2)] with r hr
  have hr_ge16 : 16 ≤ r := by
    have : 1 ≤ K := le_max_right _ _
    nlinarith
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog_sqrt : Real.log r ≤ 2 * Real.sqrt r := by
    have h1 : Real.log r = 2 * Real.log (Real.sqrt r) := by
      have hpow := Real.log_pow (Real.sqrt r) 2
      rw [Real.sq_sqrt hr_pos.le] at hpow
      push_cast at hpow
      exact hpow
    have h2 : Real.log (Real.sqrt r) ≤ Real.sqrt r - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)
    linarith
  have hsqrt_ge : 4 * K ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * K)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpos1 : Real.posLog (Real.exp (Real.exp r)) = Real.exp r := by
    rw [Real.posLog_eq_log (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp (by positivity)), Real.log_exp]
  have hpos2 : Real.posLog (Real.exp r) = r := by
    rw [Real.posLog_eq_log (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp (by positivity)), Real.log_exp]
  have hdiv_ge : (c : ℝ) ≤ r / Real.log r := by
    have hK_le : (c : ℝ) ≤ K := le_max_left _ _
    have h1 : K ≤ Real.sqrt r / 2 := by linarith [le_max_right (c : ℝ) 1]
    have h2 : Real.sqrt r / 2 ≤ r / (2 * Real.sqrt r) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.sq_sqrt hr_pos.le]
    have h3 : r / (2 * Real.sqrt r) ≤ r / Real.log r :=
      div_le_div_of_nonneg_left hr_pos.le hlogr_pos hlog_sqrt
    linarith
  rw [hpos1, hpos2]
  calc (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (r / Real.log r) := ENNReal.ofReal_le_ofReal hdiv_ge

/-- Sharpness counterexample above hyper-order `1`: for `T r = Real.exp (Real.exp r)` and shift
`c = 1`, `|T (r + 1) - T r|` fails the shift bound for every `σ ≥ 0`. -/
theorem not_exists_hasFiniteLogMeasure_shift_exp_exp {σ : ℝ} (hσ : 0 ≤ σ) :
    ¬ ∃ E : Set ℝ, HasFiniteLogMeasure E ∧
      ∀ ε > 0, ∀ᶠ r in Filter.atTop, r ∉ E →
        |Real.exp (Real.exp (r + 1)) - Real.exp (Real.exp r)| ≤
          ε * (Real.exp (Real.exp r) / r ^ σ) := by
  rintro ⟨E, hE_fin, hEv⟩
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hEv 1 zero_lt_one)
  obtain ⟨r, hr_not, hr_mem⟩ :=
    (hE_fin.frequently_notMem.and_eventually (Filter.eventually_ge_atTop (max R₀ 1))).exists
  have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr_mem
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr_mem
  have hbound := hR₀ r hrR₀ hr_not
  have hrpow_ge1 : 1 ≤ r ^ σ := Real.one_le_rpow hr1 hσ
  have hratio_ge3 : 3 * Real.exp (Real.exp r) ≤ Real.exp (Real.exp (r + 1)) := by
    have hdiff_ge : Real.log 3 ≤ Real.exp (r + 1) - Real.exp r := by
      have hlog3 : Real.log 3 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        have hval : ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) = 5 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      have hexp_diff : 2 ≤ Real.exp (r + 1) - Real.exp r := by
        rw [Real.exp_add]
        have h2 : (1 : ℝ) ≤ Real.exp r := Real.one_le_exp (by linarith)
        have h2e : 2.5 ≤ Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
          have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          linarith
        have h2r : 2.5 ≤ Real.exp r := h2e.trans (Real.exp_le_exp.mpr hr1)
        have hprod : 2.5 * Real.exp r ≤ Real.exp r * Real.exp 1 := by
          nlinarith [Real.exp_pos r]
        linarith
      exact hlog3.trans hexp_diff
    calc 3 * Real.exp (Real.exp r)
        = Real.exp (Real.log 3 + Real.exp r) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.exp (r + 1)) := Real.exp_le_exp.mpr (by linarith)
  have hdiff_ge : 2 * Real.exp (Real.exp r) ≤
      |Real.exp (Real.exp (r + 1)) - Real.exp (Real.exp r)| := by
    have hpos : 0 < Real.exp (Real.exp (r + 1)) - Real.exp (Real.exp r) := by
      linarith [Real.exp_pos (Real.exp r)]
    rw [abs_of_pos hpos]
    linarith
  have hrhs_le : 1 * (Real.exp (Real.exp r) / r ^ σ) ≤ Real.exp (Real.exp r) := by
    rw [one_mul]
    exact div_le_self (Real.exp_pos _).le hrpow_ge1
  linarith [Real.exp_pos (Real.exp r)]

end MeasureTheory
