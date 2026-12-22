module

public import PaperLib.Probability.MarkovProcess.UniformizedDrift
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Uniformizable Countable-State CTMCs: Hajek–BGT Drift Bounds and Ergodic Convergence

Extends `PaperLib.Probability.MarkovProcess.UniformizedDrift` with stationary tail and moment
bounds under bounded jump increments and continuous-time total-variation convergence:

1. **Hajek / Bertsimas–Gamarnik–Tsitsiklis (BGT) drift bounds**: `measureReal_gt_le_of_ctmcDrift`
   (geometric tail bound) and `tsum_mul_le_of_ctmcDrift` (stationary first-moment bound).
2. **Continuous-time total-variation ergodicity**: `tendsto_tvDist_ctmcSemigroup_of_invariant`,
   `tendsto_tvDist_ctmcSemigroup_of_invariant_of_exitRate_lt`,
   `tendsto_tvDist_ctmcSemigroup_two_mul_of_invariant`, and `tendsto_ctmcSemigroup_of_invariant`.
3. **Infinite-state M/M/1 and non-uniformizable witnesses**: `mm1Rates`,
   `mm1Rates_ergodic_and_hajek_bounds`, `exists_infinite_mm1_witness`, and
   `exists_not_isUniformizableRate_nat`.

## References

* Weina Wang, Qiaomin Xie, Mor Harchol-Balter, *Zero Queueing for Multi-Server Jobs*,
  arXiv:2011.10521 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Hajek / Bertsimas–Gamarnik–Tsitsiklis (BGT) drift bounds -/

section HajekBGT

private lemma min_sub_min_le_of_le (M : ℝ) {u v : ℝ} (huv : u ≤ v) :
    min v M - min u M ≤ v - u := by
  by_cases h1 : u ≤ M <;> by_cases h2 : v ≤ M <;> simp [min_def, h1, h2] <;> linarith

private lemma max_sub_max_le_of_le (z : ℝ) {a b : ℝ} (hab : a ≤ b) :
    max b z - max a z ≤ b - a := by
  by_cases h1 : a ≤ z <;> by_cases h2 : b ≤ z <;> simp [max_def, h1, h2] <;> linarith

private lemma summable_upward_drift {S : Type*} {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {V : S → ℝ} {vMax : ℝ} (hvMax0 : 0 ≤ vMax)
    (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax) (s : S) :
    Summable fun s' ↦
      ({s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') := by
  classical
  refine Summable.of_nonneg_of_le (fun s' ↦ ?_) (fun s' ↦ ?_)
    ((hq.summable_offDiag s).mul_right vMax)
  · by_cases h : s' ∈ {s' : S | s' ≠ s ∧ V s < V s'}
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg (hq.offDiag_nonneg h.1.symm) (sub_pos.mpr h.2).le
    · rw [Set.indicator_of_notMem h]
  · rcases eq_or_ne s' s with rfl | hs'; · simp
    simp only [hs', ↓reduceIte]
    by_cases h : s' ∈ {s' : S | s' ≠ s ∧ V s < V s'}
    · rw [Set.indicator_of_mem h]
      rcases eq_or_lt_of_le (hq.offDiag_nonneg (Ne.symm hs')) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hvMax s s' (Ne.symm hs') hpos)) hpos.le
    · rw [Set.indicator_of_notMem h]; exact mul_nonneg (hq.offDiag_nonneg (Ne.symm hs')) hvMax0

private lemma ctmcDrift_le_δMax_of_mono_lip {S : Type*} {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {V W : S → ℝ} {vMax δMax : ℝ} (hvMax0 : 0 ≤ vMax)
    (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hmono : ∀ a b, V a ≤ V b → W a ≤ W b) (hlip : ∀ a b, V a ≤ V b → W b - W a ≤ V b - V a)
    (hW_sum : ∀ y, Summable fun s' ↦ q y s' * (W s' - W y)) (y : S) :
    ctmcDrift q W y ≤ δMax := by
  rw [ctmcDrift_apply]
  refine ((hW_sum y).tsum_le_tsum (fun s' ↦ ?_)
    (summable_upward_drift hq hvMax0 hvMax y)).trans (hδMax y)
  rcases eq_or_ne s' y with rfl | hys; · simp
  have hqnn : 0 ≤ q y s' := hq.offDiag_nonneg (Ne.symm hys)
  by_cases hlt : V y < V s'
  · rw [Set.indicator_of_mem (⟨hys, hlt⟩ : s' ∈ {s' | s' ≠ y ∧ V y < V s'})]
    exact mul_le_mul_of_nonneg_left (hlip y s' hlt.le) hqnn
  · rw [Set.indicator_of_notMem (fun (h : s' ∈ {s' | s' ≠ y ∧ V y < V s'}) ↦ hlt h.2)]
    exact mul_nonpos_of_nonneg_of_nonpos hqnn (sub_nonpos.mpr (hmono s' y (not_lt.mp hlt)))

private lemma ctmcDrift_le_zero_of_isMax {S : Type*} {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {W : S → ℝ} {y : S} (hmax : ∀ s', W s' ≤ W y) :
    ctmcDrift q W y ≤ 0 := by
  rw [ctmcDrift_apply]
  exact tsum_nonpos fun s' ↦ by
    rcases eq_or_ne s' y with rfl | hys
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hq.offDiag_nonneg (Ne.symm hys))
        (sub_nonpos.mpr (hmax s'))

private lemma ofReal_le_add_mul_tsum_indicator {S : Type*} (B : ℝ) (hB0 : 0 ≤ B)
    {vMax : ℝ} (hvMax_pos : 0 < vMax) {V : S → ℝ} (s : S) :
    ENNReal.ofReal (V s) ≤ ENNReal.ofReal B + ENNReal.ofReal (2 * vMax) *
      ∑' m : ℕ, {s | B + 2 * (m : ℝ) * vMax < V s}.indicator 1 s := by
  by_cases hsB : V s ≤ B
  · exact (ENNReal.ofReal_le_ofReal hsB).trans le_self_add
  · have hex : ∃ k : ℕ, V s ≤ B + 2 * (k : ℝ) * vMax := by
      obtain ⟨k, hk⟩ := exists_nat_ge ((V s - B) / (2 * vMax))
      exact ⟨k, by linarith [(div_le_iff₀' (by positivity : 0 < 2 * vMax)).mp hk]⟩
    classical
    let k := Nat.find hex
    have hsum_ge : (k : ℝ≥0∞) ≤
        ∑' m : ℕ, {s | B + 2 * (m : ℝ) * vMax < V s}.indicator (1 : S → ℝ≥0∞) s := by
      have h1 : ∀ m ∈ Finset.range k,
          {s | B + 2 * (m : ℝ) * vMax < V s}.indicator (1 : S → ℝ≥0∞) s = 1 := fun m hm ↦
        Set.indicator_of_mem (lt_of_not_ge (Nat.find_min hex (Finset.mem_range.mp hm))) 1
      rw [← mul_one (k : ℝ≥0∞), ← nsmul_eq_mul, ← Finset.card_range k, ← Finset.sum_const,
        ← Finset.sum_congr rfl h1, ENNReal.tsum_eq_iSup_nat]
      exact le_iSup (fun N ↦ ∑ m ∈ Finset.range N,
        {s | B + 2 * (m : ℝ) * vMax < V s}.indicator (1 : S → ℝ≥0∞) s) k
    calc ENNReal.ofReal (V s)
        ≤ ENNReal.ofReal (B + 2 * vMax * (k : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith [Nat.find_spec hex])
      _ = ENNReal.ofReal B + ENNReal.ofReal (2 * vMax) * (k : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hB0 (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ _ := add_le_add_right (mul_le_mul_right hsum_ge _) _

section MeasureHelpers

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma tsum_indicator_measureReal_mul (π : Measure S) [IsFiniteMeasure π]
    (E : Set S) (c : ℝ) :
    Summable (fun s ↦ E.indicator (fun s ↦ π.real {s} * c) s) ∧
      ∑' s, E.indicator (fun s ↦ π.real {s} * c) s = π.real E * c := by
  have hind := Measure.tsum_indicator_apply_singleton π E (Set.to_countable E).measurableSet
  have hterm (s : S) :
      (E.indicator (fun s ↦ π {s}) s).toReal = E.indicator (fun s ↦ π.real {s}) s := by
    by_cases hs : s ∈ E <;> simp [hs, Measure.real_def]
  have hs0 : Summable fun s ↦ E.indicator (fun s ↦ π.real {s}) s :=
    (ENNReal.summable_toReal (hind.symm ▸ measure_ne_top π E)).congr hterm
  have hsum : ∑' s, E.indicator (fun s ↦ π.real {s}) s = π.real E := by
    have hr := congrArg ENNReal.toReal hind
    rw [ENNReal.tsum_toReal_eq fun s ↦ by
      by_cases hs : s ∈ E <;> simp [hs, measure_ne_top π]] at hr
    simpa only [hterm, Measure.real_def] using hr
  have heq : (fun s ↦ E.indicator (fun s ↦ π.real {s} * c) s) =
      fun s ↦ E.indicator (fun s ↦ π.real {s}) s * c := by
    ext s; by_cases hs : s ∈ E <;> simp [hs]
  rw [heq]; exact ⟨hs0.mul_right c, by rw [tsum_mul_right, hsum]⟩

private lemma measureReal_le_of_ctmcDrift_indicator_le {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsFiniteMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {W : S → ℝ} {C : ℝ} (hW : ∀ y, |W y| ≤ C)
    {E₁ E₂ : Set S} {δMax γ : ℝ}
    (hpt : ∀ y, ctmcDrift q W y ≤ E₁.indicator (fun _ ↦ δMax) y + E₂.indicator (fun _ ↦ -γ) y) :
    γ * π.real E₂ ≤ δMax * π.real E₁ := by
  have hsumW := summable_measureReal_mul_ctmcDrift_of_bdd hq hπ hW
  obtain ⟨hs1, ht1⟩ := tsum_indicator_measureReal_mul π E₁ δMax
  obtain ⟨hs2, ht2⟩ := tsum_indicator_measureReal_mul π E₂ (-γ)
  have hle : ∑' y, π.real {y} * ctmcDrift q W y ≤
      ∑' y, (E₁.indicator (fun y ↦ π.real {y} * δMax) y +
        E₂.indicator (fun y ↦ π.real {y} * (-γ)) y) := by
    refine hsumW.tsum_le_tsum (fun y ↦ ?_) (hs1.add hs2)
    calc π.real {y} * ctmcDrift q W y
        ≤ π.real {y} * (E₁.indicator (fun _ ↦ δMax) y + E₂.indicator (fun _ ↦ -γ) y) :=
          mul_le_mul_of_nonneg_left (hpt y) measureReal_nonneg
      _ = E₁.indicator (fun y ↦ π.real {y} * δMax) y +
            E₂.indicator (fun y ↦ π.real {y} * (-γ)) y := by
          by_cases h1 : y ∈ E₁ <;> by_cases h2 : y ∈ E₂ <;> simp [h1, h2, mul_add]
  rw [tsum_ctmcDrift_eq_zero_of_invariant hq hπ hW, hs1.tsum_add hs2, ht1, ht2] at hle; linarith

omit [Countable S] [MeasurableSingletonClass S] in
private lemma tendsto_measureReal_iUnion_atTop {π : Measure S} [IsFiniteMeasure π]
    {E : ℕ → Set S} (hmono : Monotone E) :
    Tendsto (fun n : ℕ ↦ π.real (E n)) atTop (𝓝 (π.real (⋃ n : ℕ, E n))) :=
  ((ENNReal.tendsto_toReal (measure_ne_top π (⋃ n, E n))).comp
    (tendsto_measure_iUnion_atTop hmono)).congr fun _ ↦ rfl

private lemma hajek_base_bound {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π)
    {V : S → ℝ} (hV : ∀ s, 0 ≤ V s) {vMax δMax B γ : ℝ} (hvMax0 : 0 ≤ vMax)
    (hδMax0 : 0 ≤ δMax) (hB0 : 0 ≤ B) (hγ : 0 < γ)
    (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hdrift : ∀ s, B < V s → ctmcDrift q V s ≤ -γ) :
    π.real {s | B < V s} ≤ δMax / (δMax + γ) := by
  let E_low : Set S := {s | V s ≤ B}
  let E_tail (n : ℕ) : Set S := {s | B < V s ∧ V s ≤ B + (n + 1 : ℝ)}
  have hmono : Monotone E_tail := fun _ _ hij _ h ↦ ⟨h.1, h.2.trans (by gcongr)⟩
  have hunion : (⋃ n : ℕ, E_tail n) = {s | B < V s} := by
    ext s; simp only [Set.mem_iUnion, E_tail, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hs ↦
      let ⟨n, hn⟩ := exists_nat_ge (V s - B); ⟨n, hs, by linarith⟩⟩
  have h_n (n : ℕ) : γ * π.real (E_tail n) ≤ δMax * π.real E_low := by
    let M : ℝ := B + (n + 1 : ℝ)
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    let W : S → ℝ := fun y ↦ min (V y) M
    have hW_bdd (y : S) : |W y| ≤ M :=
      abs_le.mpr ⟨by linarith [le_min (hV y) hM0], min_le_right _ _⟩
    have hW_sum (y : S) : Summable fun s' ↦ q y s' * (W s' - W y) :=
      summable_ctmcDrift_of_bdd hq hW_bdd y
    refine measureReal_le_of_ctmcDrift_indicator_le hq hπ hW_bdd fun y ↦ ?_
    by_cases h1 : V y ≤ B
    · rw [Set.indicator_of_mem (h1 : y ∈ E_low),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.1] : y ∉ E_tail n), add_zero]
      exact ctmcDrift_le_δMax_of_mono_lip hq hvMax0 hvMax hδMax
        (fun a b hab ↦ min_le_min_right M hab) (fun a b hab ↦ min_sub_min_le_of_le M hab)
        hW_sum y
    · have hgt : B < V y := lt_of_not_ge h1
      by_cases h2 : V y ≤ M
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem (⟨hgt, h2⟩ : y ∈ E_tail n), zero_add,
          ctmcDrift_apply]
        have hdy := hdrift y hgt
        rw [ctmcDrift_apply] at hdy
        refine ((hW_sum y).tsum_le_tsum (fun s' ↦ ?_)
          (summable_ctmcDrift_of_abs_sub_le hq (fun s' hs' ↦ hvMax y s' hs'.symm))).trans hdy
        rcases eq_or_ne s' y with rfl | hys; · simp
        exact mul_le_mul_of_nonneg_left (by
          simp [W, min_eq_left h2, sub_le_sub_right (min_le_left (V s') M) (V y)])
          (hq.offDiag_nonneg (Ne.symm hys))
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2] : y ∉ E_tail n), add_zero]
        exact ctmcDrift_le_zero_of_isMax hq fun s' ↦
          (min_le_right _ _).trans_eq (min_eq_right (lt_of_not_ge h2).le).symm
  have hle_lim : γ * π.real {s | B < V s} ≤ δMax * π.real E_low :=
    le_of_tendsto (((tendsto_measureReal_iUnion_atTop hmono).const_mul γ).trans_eq
      (by rw [hunion])) (Eventually.of_forall h_n)
  rw [show E_low = {s | B < V s}ᶜ by ext s; simp [E_low],
    probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at hle_lim
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private lemma hajek_step_bound {q : S → S → ℝ} {Λ : ℝ} (hq : IsUniformizableRate q Λ)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π)
    {V : S → ℝ} {vMax δMax B γ z : ℝ} (hvMax0 : 0 ≤ vMax) (hδMax0 : 0 ≤ δMax)
    (hBz : B ≤ z) (hγ : 0 < γ)
    (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hdrift : ∀ s, B < V s → ctmcDrift q V s ≤ -γ) :
    π.real {s | z + vMax < V s} ≤ (δMax / (δMax + γ)) * π.real {s | z - vMax < V s} := by
  let E_band : Set S := {s | z - vMax < V s ∧ V s ≤ z + vMax}
  let E_tail (n : ℕ) : Set S := {s | z + vMax < V s ∧ V s ≤ z + 2 * vMax + (n + 1 : ℝ)}
  have hmono : Monotone E_tail := fun _ _ hij _ h ↦ ⟨h.1, h.2.trans (by gcongr)⟩
  have hunion : (⋃ n : ℕ, E_tail n) = {s | z + vMax < V s} := by
    ext s; simp only [Set.mem_iUnion, E_tail, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hs ↦
      let ⟨n, hn⟩ := exists_nat_ge (V s - (z + 2 * vMax)); ⟨n, hs, by linarith⟩⟩
  have h_n (n : ℕ) : γ * π.real (E_tail n) ≤ δMax * π.real E_band := by
    let M : ℝ := z + 2 * vMax + (n + 1 : ℝ)
    have hzM : z ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let W : S → ℝ := fun y ↦ min (max (V y) z) M
    have hW_bdd (y : S) : |W y| ≤ max |z| |M| := abs_le.mpr
      ⟨by linarith [le_min (le_max_right (V y) z) hzM, neg_abs_le z, le_max_left |z| |M|],
       (min_le_right _ _).trans ((le_abs_self M).trans (le_max_right |z| |M|))⟩
    have hW_sum (y : S) : Summable fun s' ↦ q y s' * (W s' - W y) :=
      summable_ctmcDrift_of_bdd hq hW_bdd y
    refine measureReal_le_of_ctmcDrift_indicator_le hq hπ hW_bdd fun y ↦ ?_
    by_cases h1 : V y ≤ z - vMax
    · have h0 : ctmcDrift q W y = 0 := by
        rw [ctmcDrift_apply]; refine (tsum_congr fun s' ↦ ?_).trans tsum_zero
        rcases eq_or_ne s' y with rfl | hys; · simp
        rcases eq_or_lt_of_le (hq.offDiag_nonneg (Ne.symm hys)) with hq0 | hqpos
        · rw [← hq0, zero_mul]
        · have hle : V s' ≤ z := by linarith [(abs_le.mp (hvMax y s' (Ne.symm hys) hqpos)).2]
          simp [W, max_eq_right hle, max_eq_right (show V y ≤ z by linarith)]
      rw [h0, Set.indicator_of_notMem (fun h ↦ by linarith [h.1] : y ∉ E_band),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.1] : y ∉ E_tail n), add_zero]
    · have hgt1 : z - vMax < V y := lt_of_not_ge h1
      by_cases h2 : V y ≤ z + vMax
      · rw [Set.indicator_of_mem (⟨hgt1, h2⟩ : y ∈ E_band),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1] : y ∉ E_tail n), add_zero]
        exact ctmcDrift_le_δMax_of_mono_lip hq hvMax0 hvMax hδMax
          (fun a b hab ↦ min_le_min_right M (max_le_max_right z hab))
          (fun a b hab ↦ (min_sub_min_le_of_le M (max_le_max_right z hab)).trans
            (max_sub_max_le_of_le z hab)) hW_sum y
      · have hgt2 : z + vMax < V y := lt_of_not_ge h2
        have hnband : y ∉ E_band := fun h ↦ by linarith [h.2]
        by_cases h3 : V y ≤ M
        · rw [Set.indicator_of_notMem hnband,
            Set.indicator_of_mem (⟨hgt2, h3⟩ : y ∈ E_tail n), zero_add, ctmcDrift_apply]
          have hWy : W y = V y := by
            simp [W, max_eq_left (by linarith : z ≤ V y), min_eq_left h3]
          refine ((hW_sum y).tsum_le_tsum (fun s' ↦ ?_)
            (summable_ctmcDrift_of_abs_sub_le hq (fun s' hs' ↦ hvMax y s' hs'.symm))).trans ?_
          · rcases eq_or_ne s' y with rfl | hys; · simp
            rcases eq_or_lt_of_le (hq.offDiag_nonneg (Ne.symm hys)) with hq0 | hqpos
            · rw [← hq0, zero_mul, zero_mul]
            · have hs'_z : z ≤ V s' := by linarith [(abs_le.mp (hvMax y s' (Ne.symm hys) hqpos)).1]
              have hWs' : W s' ≤ V s' := by simp only [W, max_eq_left hs'_z]; exact min_le_left _ _
              exact mul_le_mul_of_nonneg_left (by linarith) hqpos.le
          · have hdy := hdrift y (by linarith)
            rw [ctmcDrift_apply] at hdy
            exact hdy
        · rw [Set.indicator_of_notMem hnband,
            Set.indicator_of_notMem (fun h ↦ by linarith [h.2] : y ∉ E_tail n), add_zero]
          exact ctmcDrift_le_zero_of_isMax hq fun s' ↦
            (min_le_right _ _).trans_eq
              (min_eq_right ((lt_of_not_ge h3).le.trans (le_max_left _ _))).symm
  have hle_lim : γ * π.real {s | z + vMax < V s} ≤ δMax * π.real E_band :=
    le_of_tendsto (((tendsto_measureReal_iUnion_atTop hmono).const_mul γ).trans_eq
      (by rw [hunion])) (Eventually.of_forall h_n)
  have hsub : {s | z + vMax < V s} ⊆ {s | z - vMax < V s} := fun s (hs : z + vMax < V s) ↦ by
    change z - vMax < V s; linarith
  have hband_eq : E_band = {s | z - vMax < V s} \ {s | z + vMax < V s} := by
    ext s; simp [E_band, not_lt]
  rw [hband_eq, measureReal_sdiff hsub (Set.to_countable _).measurableSet] at hle_lim
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith

/-- **Hajek / BGT geometric tail bound for uniformizable CTMCs.** -/
theorem measureReal_gt_le_of_ctmcDrift {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {V : S → ℝ} (hV : ∀ s, 0 ≤ V s)
    {vMax δMax B γ : ℝ} (hvMax0 : 0 ≤ vMax) (hδMax0 : 0 ≤ δMax) (hB0 : 0 ≤ B)
    (hγ : 0 < γ) (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hdrift : ∀ s, B < V s → ctmcDrift q V s ≤ -γ) (m : ℕ) :
    π.real {s | B + 2 * (m : ℝ) * vMax < V s} ≤ (δMax / (δMax + γ)) ^ (m + 1) := by
  induction m with
  | zero => simpa using hajek_base_bound hq hπ hV hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift
  | succ m ih =>
    let z : ℝ := B + (2 * (m : ℝ) + 1) * vMax
    have hstep := hajek_step_bound hq hπ hvMax0 hδMax0
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1) hvMax0])
      hγ hvMax hδMax hdrift (z := z)
    rw [show z + vMax = B + 2 * ((m + 1 : ℕ) : ℝ) * vMax by dsimp only [z]; push_cast; ring,
      show z - vMax = B + 2 * (m : ℝ) * vMax by dsimp only [z]; ring] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (div_nonneg hδMax0 (by linarith))).trans_eq
      (by ring))

/-- **Hajek / BGT stationary moment bound for uniformizable CTMCs.** -/
theorem tsum_mul_le_of_ctmcDrift {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) {V : S → ℝ} (hV : ∀ s, 0 ≤ V s)
    {vMax δMax B γ : ℝ} (hvMax0 : 0 ≤ vMax) (hδMax0 : 0 ≤ δMax) (hB0 : 0 ≤ B)
    (hγ : 0 < γ) (hvMax : ∀ s s', s ≠ s' → 0 < q s s' → |V s' - V s| ≤ vMax)
    (hδMax : ∀ s, (∑' s',
      {s' : S | s' ≠ s ∧ V s < V s'}.indicator (fun s' ↦ q s s' * (V s' - V s)) s') ≤ δMax)
    (hdrift : ∀ s, B < V s → ctmcDrift q V s ≤ -γ) :
    Summable (fun s ↦ π.real {s} * V s) ∧
      ∑' s, π.real {s} * V s ≤ B + 2 * vMax * δMax / γ := by
  let r : ℝ := δMax / (δMax + γ)
  have hr0 : 0 ≤ r := div_nonneg hδMax0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htail (m : ℕ) : π.real {s | B + 2 * (m : ℝ) * vMax < V s} ≤ r ^ (m + 1) :=
    measureReal_gt_le_of_ctmcDrift hq hπ hV hvMax0 hδMax0 hB0 hγ hvMax hδMax hdrift m
  have hpi_univ : ∑' s : S, π {s} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
  have hpi_sum : Summable fun s : S ↦ π.real {s} :=
    ENNReal.summable_toReal (hpi_univ ▸ ENNReal.one_ne_top)
  rcases eq_or_lt_of_le hvMax0 with rfl | hvMax_pos
  · have hzero_set : π.real {s | B < V s} = 0 := le_antisymm
      (ge_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun m ↦ by simpa using htail m))
      measureReal_nonneg
    have hpt (s : S) : π.real {s} * V s ≤ π.real {s} * B := by
      by_cases hs : B < V s
      · have hpi0 : π.real {s} = 0 := le_antisymm
          ((measureReal_mono (Set.singleton_subset_iff.mpr hs)).trans_eq hzero_set)
          measureReal_nonneg
        simp [hpi0]
      · exact mul_le_mul_of_nonneg_left (not_lt.mp hs) measureReal_nonneg
    have hVsum := Summable.of_nonneg_of_le (fun s ↦ mul_nonneg measureReal_nonneg (hV s))
      hpt (hpi_sum.mul_right B)
    have hpi_tsum : ∑' s : S, π.real {s} = 1 := by
      have hr := congrArg ENNReal.toReal hpi_univ
      rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top π _), ENNReal.toReal_one] at hr
      simpa only [Measure.real_def] using hr
    exact ⟨hVsum, (hVsum.tsum_le_tsum hpt (hpi_sum.mul_right B)).trans_eq
      (by rw [tsum_mul_right, hpi_tsum]; simp)⟩
  · let A : ℕ → Set S := fun m ↦ {s | B + 2 * (m : ℝ) * vMax < V s}
    have htsum_geom : ∑' m : ℕ, r ^ (m + 1) = δMax / γ := by
      rw [show (∑' m : ℕ, r ^ (m + 1)) = r * ∑' m : ℕ, r ^ m by
          simp_rw [pow_succ', tsum_mul_left], tsum_geometric_of_lt_one hr0 hr1]
      dsimp only [r]; field_simp [show δMax + γ ≠ 0 by linarith, hγ.ne']; ring
    have hcomm : ∑' s : S, ∑' m : ℕ, π {s} * (A m).indicator (1 : S → ℝ≥0∞) s ≤
        ENNReal.ofReal (δMax / γ) := by
      rw [tsum_comm]
      have hm_le (m : ℕ) : (∑' s : S, π {s} * (A m).indicator (1 : S → ℝ≥0∞) s) ≤
          ENNReal.ofReal (r ^ (m + 1)) := by
        have hind : ∑' s : S, π {s} * (A m).indicator (1 : S → ℝ≥0∞) s = π (A m) := by
          rw [← Measure.tsum_indicator_apply_singleton π (A m) (Set.to_countable _).measurableSet]
          exact tsum_congr fun s ↦ by by_cases hs : s ∈ A m <;> simp [hs]
        rw [hind, ← ENNReal.ofReal_toReal (measure_ne_top π (A m))]
        exact ENNReal.ofReal_le_ofReal (htail m)
      have hgeom_sum : Summable fun m : ℕ ↦ r ^ (m + 1) :=
        ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun m ↦ (pow_succ' r m).symm
      exact (tsum_le_tsum hm_le).trans_eq <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hr0 _) hgeom_sum, htsum_geom]
    have htotal_enn : ∑' s : S, π {s} * ENNReal.ofReal (V s) ≤
        ENNReal.ofReal (B + 2 * vMax * δMax / γ) := by
      have hmul_le (s : S) : π {s} * ENNReal.ofReal (V s) ≤ π {s} * ENNReal.ofReal B +
          ENNReal.ofReal (2 * vMax) * ∑' m : ℕ, π {s} * (A m).indicator (1 : S → ℝ≥0∞) s := by
        refine (mul_le_mul_right
          (ofReal_le_add_mul_tsum_indicator B hB0 hvMax_pos s) _).trans_eq ?_
        rw [mul_add, ← mul_assoc, mul_comm (π {s}), mul_assoc, ← ENNReal.tsum_mul_left]
        congr 1; simp_rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun m ↦ mul_left_comm _ _ _
      calc ∑' s : S, π {s} * ENNReal.ofReal (V s)
          ≤ ∑' s : S, (π {s} * ENNReal.ofReal B +
              ENNReal.ofReal (2 * vMax) * ∑' m : ℕ, π {s} * (A m).indicator 1 s) :=
            tsum_le_tsum hmul_le
        _ = (∑' s : S, π {s}) * ENNReal.ofReal B + ENNReal.ofReal (2 * vMax) *
              ∑' s : S, ∑' m : ℕ, π {s} * (A m).indicator (1 : S → ℝ≥0∞) s := by
            rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
              ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ ≤ 1 * ENNReal.ofReal B + ENNReal.ofReal (2 * vMax) * ENNReal.ofReal (δMax / γ) := by
            rw [hpi_univ]; exact add_le_add_right (mul_le_mul_right hcomm _) _
        _ = ENNReal.ofReal (B + 2 * vMax * δMax / γ) := by
            rw [one_mul, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hB0 (by positivity), mul_div_assoc]
    have hmul_eq (s : S) : π {s} * ENNReal.ofReal (V s) = ENNReal.ofReal (π.real {s} * V s) := by
      rw [Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top π {s})]
    have hne_top : ∑' s : S, ENNReal.ofReal (π.real {s} * V s) ≠ ∞ := by
      simp_rw [← hmul_eq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal_enn
    have hVsum : Summable fun s ↦ π.real {s} * V s := (ENNReal.summable_toReal hne_top).congr
      fun s ↦ ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (hV s))
    refine ⟨hVsum, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg measureReal_nonneg (hV s)) hVsum]
    simpa only [← hmul_eq] using htotal_enn

end MeasureHelpers

end HajekBGT

/-! ### 2. Ergodic total-variation convergence and infinite-state witnesses -/

section ErgodicTVAndWitnesses

variable {S : Type*} [MeasurableSpace S]

private lemma hasSum_poisson_weights_real (a : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-a) * (a ^ n / (n.factorial : ℝ))) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring

private lemma isProbabilityMeasure_comp {κ : Kernel S S} [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] : IsProbabilityMeasure (κ ∘ₘ ν) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]; simp⟩

private lemma probReal_le_one_of_prob (μ : Measure S) [IsProbabilityMeasure μ] (A : Set S) :
    μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ

private lemma tvDist_le_two_of_prob (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDist μ ν ≤ 2 :=
  (tvDist_le_add (μ := μ) (ν := ν)).trans_eq (by rw [probReal_univ, probReal_univ]; norm_num)

section CountableErgodic

variable [Countable S] [MeasurableSingletonClass S]

private lemma ctmcKernel_comp_tvDist_le {q : S → S → ℝ} {Λ t : ℝ}
    (hq : IsUniformizableRate q Λ) (ht : 0 ≤ t) (π ν : Measure S)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (htail : ∀ n ≥ N, tvDist (((unifKernel q Λ) ^ n) ∘ₘ ν) π ≤ δ) :
    tvDist ((ctmcKernel q Λ t) ∘ₘ ν) π ≤
      4 * (∑ n ∈ Finset.range N, Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) +
        2 * δ := by
  let _ := isMarkovKernel_unifKernel hq; let _ := isMarkovKernel_ctmcKernel hq ht
  have hprob_t : IsProbabilityMeasure ((ctmcKernel q Λ t) ∘ₘ ν) := isProbabilityMeasure_comp ν
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))
  have hw_nn (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (pow_nonneg (mul_nonneg hq.pos.le ht) n) (Nat.cast_nonneg _))
  have hw_sum : HasSum w 1 := hasSum_poisson_weights_real (Λ * t)
  let c : ℝ := 2 * (∑ n ∈ Finset.range N, w n) + δ
  have hc0 : 0 ≤ c :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ ↦ hw_nn n)) hδ0
  have hevent (A : Set S) (hA : MeasurableSet A) :
      ((ctmcKernel q Λ t) ∘ₘ ν) A ≤ π A + ENNReal.ofReal c := by
    have hμ (n : ℕ) : IsProbabilityMeasure (((unifKernel q Λ) ^ n) ∘ₘ ν) :=
      isProbabilityMeasure_comp ν
    have hreal_eq : ((ctmcKernel q Λ t) ∘ₘ ν).real A =
        ∑' n : ℕ, w n * (((unifKernel q Λ) ^ n) ∘ₘ ν).real A := by
      have hr := congrArg ENNReal.toReal (ctmcKernel_comp_apply q Λ t ν A)
      rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)] at hr
      simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn _), w]
        using hr
    have hsum1 : Summable fun n : ℕ ↦ w n * (((unifKernel q Λ) ^ n) ∘ₘ ν).real A :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) measureReal_nonneg)
        (fun n ↦ mul_le_of_le_one_right (hw_nn n)
          (by have := hμ n; exact probReal_le_one_of_prob _ A)) hw_sum.summable
    have hsum_tv : Summable fun n : ℕ ↦ w n * tvDist (((unifKernel q Λ) ^ n) ∘ₘ ν) π :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) tvDist_nonneg)
        (fun n ↦ mul_le_mul_of_nonneg_left (by have := hμ n; exact tvDist_le_two_of_prob _ _)
          (hw_nn n)) (hw_sum.summable.mul_right 2)
    have hsum_abs : Summable fun n : ℕ ↦
        w n * |(((unifKernel q Λ) ^ n) ∘ₘ ν).real A - π.real A| :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (abs_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (by have := hμ n; exact abs_measureReal_sub_le_tvDist hA) (hw_nn n)) hsum_tv
    have hsum_norm : Summable fun n : ℕ ↦
        ‖w n * ((((unifKernel q Λ) ^ n) ∘ₘ ν).real A - π.real A)‖ := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _)] using hsum_abs
    have hdiff_le : |((ctmcKernel q Λ t) ∘ₘ ν).real A - π.real A| ≤ c := by
      rw [hreal_eq, show π.real A = ∑' n : ℕ, w n * π.real A by
          rw [tsum_mul_right, hw_sum.tsum_eq, one_mul],
        ← hsum1.tsum_sub (hw_sum.summable.mul_right _)]
      have h1 : |∑' n : ℕ, w n * ((((unifKernel q Λ) ^ n) ∘ₘ ν).real A - π.real A)| ≤
          ∑' n : ℕ, w n * |(((unifKernel q Λ) ^ n) ∘ₘ ν).real A - π.real A| := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn _)] using
          norm_tsum_le_tsum_norm hsum_norm
      rw [show (fun n : ℕ ↦ w n * (((unifKernel q Λ) ^ n) ∘ₘ ν).real A - w n * π.real A) =
        fun n ↦ w n * ((((unifKernel q Λ) ^ n) ∘ₘ ν).real A - π.real A) by ext n; ring]
      have h2 := hsum_abs.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
        (by have := hμ n; exact abs_measureReal_sub_le_tvDist hA) (hw_nn n)) hsum_tv
      have hhead : ∑ n ∈ Finset.range N, w n * tvDist (((unifKernel q Λ) ^ n) ∘ₘ ν) π ≤
          2 * ∑ n ∈ Finset.range N, w n := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
        have := hμ n; exact (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right (tvDist_le_two_of_prob _ _) (hw_nn n))
      have htail_le : ∑' k : ℕ, w (k + N) * tvDist (((unifKernel q Λ) ^ (k + N)) ∘ₘ ν) π ≤ δ :=
        calc ∑' k : ℕ, w (k + N) * tvDist (((unifKernel q Λ) ^ (k + N)) ∘ₘ ν) π
            ≤ ∑' k : ℕ, w (k + N) * δ := ((summable_nat_add_iff N).mpr hsum_tv).tsum_le_tsum
                (fun k ↦ mul_le_mul_of_nonneg_left (htail _ (Nat.le_add_left N k)) (hw_nn _))
                (((summable_nat_add_iff N).mpr hw_sum.summable).mul_right _)
          _ = (∑' k : ℕ, w (k + N)) * δ := tsum_mul_right
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by
              have hnn : 0 ≤ ∑ n ∈ Finset.range N, w n := Finset.sum_nonneg fun n _ ↦ hw_nn n
              linarith [hw_sum.summable.sum_add_tsum_nat_add N, hw_sum.tsum_eq]) hδ0
          _ = δ := one_mul _
      exact h1.trans (h2.trans ((hsum_tv.sum_add_tsum_nat_add N).symm.le.trans
        (add_le_add hhead htail_le)))
    calc ((ctmcKernel q Λ t) ∘ₘ ν) A
        = ENNReal.ofReal (((ctmcKernel q Λ t) ∘ₘ ν).real A) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (π.real A + c) :=
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hdiff_le).2])
      _ = π A + ENNReal.ofReal c := by
          rw [ENNReal.ofReal_add measureReal_nonneg hc0,
            Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have htv : tvDist ((ctmcKernel q Λ t) ∘ₘ ν) π ≤ 2 * c := by
    simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        ((etvDist_le_two_mul_iff (by simp)).mpr hevent)
  exact htv.trans_eq (by dsimp only [c]; ring)

/-- **Continuous-time total-variation convergence to equilibrium** for an irreducible
uniformizable CTMC whose uniformized chain `unifKernel q Λ` is aperiodic. -/
theorem tendsto_tvDist_ctmcSemigroup_of_invariant {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π)
    (ha : (unifKernel q Λ).IsAperiodic) (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ ↦ tvDist ((ctmcKernel q Λ t) ∘ₘ ν) π) atTop (𝓝 0) := by
  let _ := isMarkovKernel_unifKernel hq
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (Kernel.Invariant.tendsto_tvDist_pow_comp hπ ha ν))
    (ε / 4) (by positivity)
  have hterm (n : ℕ) : Tendsto
      (fun t : ℝ ↦ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (Tendsto.const_mul_atTop hq.pos tendsto_id)).div_const (n.factorial : ℝ)
    rw [zero_div] at hdiv
    exact hdiv.congr fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
  have hfin : Tendsto (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range N) fun n _ ↦ hterm n
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 8) (by positivity)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hhead_nn : 0 ≤ ∑ n ∈ Finset.range N,
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg hq.pos.le ht0) n) (Nat.cast_nonneg _))
  have hhead_lt : ∑ n ∈ Finset.range N,
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) < ε / 8 := by
    simpa [Real.dist_eq, abs_of_nonneg hhead_nn] using hT t ((le_max_left T 0).trans ht)
  have htv := ctmcKernel_comp_tvDist_le hq ht0 π ν N (δ := ε / 4) (by positivity) fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg tvDist_nonneg] using (hN n hn).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]; linarith

/-- Total-variation convergence when `unifKernel q Λ` has at least one strict slack state
`exitRate q x < Λ`. -/
theorem tendsto_tvDist_ctmcSemigroup_of_invariant_of_exitRate_lt {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    (hx : ∃ x, exitRate q x < Λ) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : (unifKernel q Λ).Invariant π) (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ ↦ tvDist ((ctmcKernel q Λ t) ∘ₘ ν) π) atTop (𝓝 0) :=
  tendsto_tvDist_ctmcSemigroup_of_invariant hq hπ
    (isAperiodic_unifKernel_of_exists_exitRate_lt hq hx) ν

/-- Unconditional continuous-time TV convergence for any irreducible uniformizable CTMC when
uniformized at clock rate `2 * Λ`. -/
theorem tendsto_tvDist_ctmcSemigroup_two_mul_of_invariant {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ ↦ tvDist ((ctmcKernel q (2 * Λ) t) ∘ₘ ν) π) atTop (𝓝 0) := by
  have hle : Λ ≤ 2 * Λ := by linarith [hq.pos]
  have hirr2 : (unifKernel q (2 * Λ)).IsIrreducible Measure.count :=
    (isIrreducible_unifKernel_iff_of_le hq hle).mp ‹_›
  exact tendsto_tvDist_ctmcSemigroup_of_invariant (hq.mono hle)
    (invariant_unifKernel_of_le hq hle hπ) (isAperiodic_unifKernel_two_mul hq) ν

/-- Pointwise convergence of `ctmcSemigroup q Λ t f x` to `∫ y, f y ∂π` for every bounded
observable `f` when `unifKernel q Λ` is irreducible and aperiodic. -/
theorem tendsto_ctmcSemigroup_of_invariant {q : S → S → ℝ} {Λ : ℝ}
    (hq : IsUniformizableRate q Λ) [(unifKernel q Λ).IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : (unifKernel q Λ).Invariant π)
    (ha : (unifKernel q Λ).IsAperiodic) {f : S → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : S) :
    Tendsto (fun t : ℝ ↦ ctmcSemigroup q Λ t f x) atTop (𝓝 (∫ y, f y ∂π)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hfM x)
  have hdiff (t : ℝ) (ht : 0 ≤ t) :
      |ctmcSemigroup q Λ t f x - ∫ y, f y ∂π| ≤
        M * tvDist ((ctmcKernel q Λ t) ∘ₘ Measure.dirac x) π := by
    let _ := isMarkovKernel_ctmcKernel hq ht
    have hf_bm : IsBoundedMeasurable f := ⟨Measurable.of_discrete, M, hfM⟩
    rw [Measure.dirac_bind (ctmcKernel q Λ t).measurable x,
      ← integral_ctmcKernel_eq_ctmcSemigroup hq ht hfM x,
      integral_countable hf_bm.integrable_finite, integral_countable hf_bm.integrable_finite]
    simp only [smul_eq_mul]
    have hsum_int (μ : Measure S) [IsFiniteMeasure μ] : Summable fun y ↦ μ.real {y} * f y := by
      have h := hf_bm.integrable_finite (μ := μ); rw [← Measure.sum_smul_dirac μ] at h
      exact Summable.of_abs ((h.summable_of_dirac).congr fun y ↦ by
        rw [Measure.real_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    have hsum_prod : Summable fun y ↦ M * |(ctmcKernel q Λ t x).real {y} - π.real {y}| :=
      summable_abs_measureReal_singleton_sub.mul_left M
    have hsum_diff_norm :
        Summable fun y ↦ ‖((ctmcKernel q Λ t x).real {y} - π.real {y}) * f y‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hsum_prod
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hfM y) (abs_nonneg _)
    have hsum_diff_abs : Summable fun y ↦ |((ctmcKernel q Λ t x).real {y} - π.real {y}) * f y| :=
      hsum_diff_norm.congr fun y ↦ Real.norm_eq_abs _
    have hnorm_le : |∑' y, ((ctmcKernel q Λ t x).real {y} - π.real {y}) * f y| ≤
        ∑' y, |((ctmcKernel q Λ t x).real {y} - π.real {y}) * f y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff_norm
    calc |∑' y, (ctmcKernel q Λ t x).real {y} * f y - ∑' y, π.real {y} * f y|
        = |∑' y, ((ctmcKernel q Λ t x).real {y} - π.real {y}) * f y| := by
          rw [← (hsum_int _).tsum_sub (hsum_int π)]; congr 1; exact tsum_congr fun y ↦ by ring
      _ ≤ ∑' y, M * |(ctmcKernel q Λ t x).real {y} - π.real {y}| :=
          hnorm_le.trans (hsum_diff_abs.tsum_le_tsum (fun y ↦ by
            rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hfM y) (abs_nonneg _))
            hsum_prod)
      _ = M * tvDist (ctmcKernel q Λ t x) π := by rw [tsum_mul_left, tvDist_eq_tsum_abs_singleton]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (tendsto_tvDist_ctmcSemigroup_of_invariant hq hπ ha (Measure.dirac x)))
    (ε / (M + 1)) (div_pos hε (by linarith))
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htv_lt : tvDist ((ctmcKernel q Λ t) ∘ₘ Measure.dirac x) π < ε / (M + 1) := by
    simpa [Real.dist_eq, abs_of_nonneg tvDist_nonneg] using hT t ((le_max_left T 0).trans ht)
  rw [Real.dist_eq]
  exact (hdiff t ht0).trans_lt ((mul_le_mul_of_nonneg_left htv_lt.le hM0).trans_lt
    ((mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))).trans_eq
      (mul_div_cancel₀ ε (by linarith))))

end CountableErgodic

private lemma tsum_eq_add_of_support_two {f : ℕ → ℝ} {a b : ℕ} (hab : a ≠ b)
    (hf : ∀ m, m ≠ a → m ≠ b → f m = 0) : ∑' m : ℕ, f m = f a + f b :=
  (tsum_eq_sum fun m hm ↦ hf m (fun h ↦ hm (by simp [h])) (fun h ↦ hm (by simp [h]))).trans
    (Finset.sum_pair hab)

/-- Transition rate matrix of an $M/M/1$ birth–death queue on $\mathbb{N}$ with arrival rate
$\lambda$ (`n ↦ n + 1`) and service rate $\mu$ (`n + 1 ↦ n`). -/
def mm1Rates (lam mu : ℝ) (n m : ℕ) : ℝ :=
  if m = n + 1 then lam else if n = m + 1 then mu else 0

/-- Definitional expansion of `ProbabilityTheory.mm1Rates`. -/
theorem mm1Rates_def (lam mu : ℝ) :
    mm1Rates lam mu = fun n m ↦ if m = n + 1 then lam else if n = m + 1 then mu else 0 := by
  ext n m; simp only [mm1Rates]

/-- Pointwise evaluation of `ProbabilityTheory.mm1Rates`. -/
@[simp, grind =] theorem mm1Rates_apply (lam mu : ℝ) (n m : ℕ) :
    mm1Rates lam mu n m = if m = n + 1 then lam else if n = m + 1 then mu else 0 := by
  simp only [mm1Rates]

/-- Exit rate of `mm1Rates lam mu` at state `0` equals `lam`. -/
theorem exitRate_mm1Rates_zero (lam mu : ℝ) : exitRate (mm1Rates lam mu) 0 = lam := by
  rw [exitRate_apply, tsum_eq_single 1]
  · simp [mm1Rates_apply]
  · intro m hm; rcases eq_or_ne m 0 with rfl | hm0 <;> simp [mm1Rates_apply, hm]

/-- Exit rate of `mm1Rates lam mu` at state `n + 1` equals `lam + mu`. -/
theorem exitRate_mm1Rates_succ (lam mu : ℝ) (n : ℕ) :
    exitRate (mm1Rates lam mu) (n + 1) = lam + mu := by
  rw [exitRate_apply, tsum_eq_add_of_support_two (a := n) (b := n + 2) (by omega) fun m h1 h2 ↦ by
    by_cases heq : m = n + 1 <;>
      simp [heq, mm1Rates_apply, show m ≠ n + 1 + 1 by omega, show n ≠ m by omega]]
  simp only [mm1Rates_apply, show n ≠ n + 1 by omega, show n + 2 ≠ n + 1 by omega,
    show n ≠ n + 1 + 1 by omega, show n + 2 = n + 1 + 1 by omega, ↓reduceIte]; ring

/-- `mm1Rates lam mu` is uniformizable at clock rate `lam + mu` for `0 < lam`, `0 < mu`. -/
theorem isUniformizableRate_mm1Rates {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    IsUniformizableRate (mm1Rates lam mu) (lam + mu) := by
  rw [isUniformizableRate_iff]
  refine ⟨add_pos hlam hmu, fun n m _ ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · simp only [mm1Rates_apply]; split_ifs <;> linarith
  · refine summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    by_cases hmn : m = n <;>
      simp [hmn, show m ≠ n + 1 by omega, show n ≠ m + 1 by omega, mm1Rates_apply]
  · cases n with
    | zero => rw [exitRate_mm1Rates_zero]; linarith
    | succ n => rw [exitRate_mm1Rates_succ]

/-- The uniformized M/M/1 kernel at rate `lam + mu` is irreducible for `0 < lam`, `0 < mu`. -/
theorem isIrreducible_unifKernel_mm1Rates {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (unifKernel (mm1Rates lam mu) (lam + mu)).IsIrreducible Measure.count := by
  have hup (n : ℕ) : (unifKernel (mm1Rates lam mu) (lam + mu)).Reaches n (n + 1) :=
    Kernel.reaches_of_pos <| by
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos, unifMatrix_of_ne _ _ (by omega),
        mm1Rates_apply]
      simp only [↓reduceIte]; exact div_pos hlam (add_pos hlam hmu)
  have hdown (n : ℕ) : (unifKernel (mm1Rates lam mu) (lam + mu)).Reaches (n + 1) n :=
    Kernel.reaches_of_pos <| by
      rw [unifKernel_apply_singleton, ENNReal.ofReal_pos, unifMatrix_of_ne _ _ (by omega),
        mm1Rates_apply]
      simp only [show n ≠ n + 1 + 1 by omega, ↓reduceIte]; exact div_pos hmu (add_pos hlam hmu)
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

/-- Generator drift of `V n = n` under `mm1Rates lam mu` at `0` equals `lam`. -/
theorem ctmcDrift_mm1Rates_natCast_zero (lam mu : ℝ) :
    ctmcDrift (mm1Rates lam mu) (fun n : ℕ ↦ (n : ℝ)) 0 = lam := by
  rw [ctmcDrift_apply, tsum_eq_single 1]
  · simp [mm1Rates_apply]
  · intro m hm; rcases eq_or_ne m 0 with rfl | hm0 <;> simp [mm1Rates_apply, hm]

/-- Generator drift of `V n = n` under `mm1Rates lam mu` at `n + 1` equals `lam - mu`. -/
theorem ctmcDrift_mm1Rates_natCast_succ (lam mu : ℝ) (n : ℕ) :
    ctmcDrift (mm1Rates lam mu) (fun k : ℕ ↦ (k : ℝ)) (n + 1) = lam - mu := by
  rw [ctmcDrift_apply, tsum_eq_add_of_support_two (a := n) (b := n + 2) (by omega)
    fun m _ _ ↦ by simp [mm1Rates_apply, show m ≠ n + 1 + 1 by omega, show n ≠ m by omega]]
  simp only [mm1Rates_apply, show n ≠ n + 1 + 1 by omega, show n + 2 = n + 1 + 1 by omega,
    ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

/-- **Positive `[Nontrivial]` infinite-state M/M/1 queue witness (`0 < λ < μ`)**:
proves positive recurrence, unique invariant measure `π`, Hajek tail & moment bounds, and TV
convergence from any initial law. -/
theorem mm1Rates_ergodic_and_hajek_bounds {lam mu : ℝ} (hlam : 0 < lam) (hmu_gt : lam < mu) :
    let q := mm1Rates lam mu
    let Λ := lam + mu
    let hq := isUniformizableRate_mm1Rates hlam (hlam.trans hmu_gt)
    (∀ n : ℕ, @Kernel.IsPositiveRecurrent ℕ _ (unifKernel q Λ) (isMarkovKernel_unifKernel hq) n) ∧
      (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (unifKernel q Λ).Invariant π) ∧
      ∀ (π : Measure ℕ) [IsProbabilityMeasure π], (unifKernel q Λ).Invariant π →
        (∀ k : ℕ, π.real {n : ℕ | 2 * (k : ℝ) < (n : ℝ)} ≤ (lam / mu) ^ (k + 1)) ∧
        Summable (fun n : ℕ ↦ π.real {n} * (n : ℝ)) ∧
        ∑' n : ℕ, π.real {n} * (n : ℝ) ≤ 2 * lam / (mu - lam) ∧
        ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
          Tendsto (fun t : ℝ ↦ tvDist ((ctmcKernel q Λ t) ∘ₘ ν) π) atTop (𝓝 0) := by
  intro q Λ hq
  have hirr := isIrreducible_unifKernel_mm1Rates hlam (hlam.trans hmu_gt)
  have hV_sum (n : ℕ) : Summable fun m : ℕ ↦ q n m * ((m : ℝ) - (n : ℝ)) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      simp [q, mm1Rates_apply, show m ≠ n + 1 by omega, show n ≠ m + 1 by omega]
  have hdrift_A : ∀ n ∉ ({0} : Set ℕ),
      Summable (fun m : ℕ ↦ q n m * ((m : ℝ) - (n : ℝ))) ∧
        ctmcDrift q (fun k : ℕ ↦ (k : ℝ)) n ≤ -(mu - lam) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact ⟨hV_sum (k + 1), by rw [ctmcDrift_mm1Rates_natCast_succ]; linarith⟩
  refine ⟨isPositiveRecurrent_unifKernel_of_drift hq {0} (Set.finite_singleton 0)
    (Set.singleton_nonempty 0) (mu - lam) (sub_pos.mpr hmu_gt) (fun n : ℕ ↦ (n : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hdrift_A (fun a _ ↦ hV_sum a),
    existsUnique_invariant_unifKernel_of_drift hq {0} (Set.finite_singleton 0)
    (Set.singleton_nonempty 0) (mu - lam) (sub_pos.mpr hmu_gt) (fun n : ℕ ↦ (n : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hdrift_A (fun a _ ↦ hV_sum a), fun π _ hπ ↦ ?_⟩
  have hvMax : ∀ n m : ℕ, n ≠ m → 0 < q n m → |(m : ℝ) - (n : ℝ)| ≤ 1 := by
    intro n m _ hqpos; simp only [q, mm1Rates_apply] at hqpos
    by_cases h1 : m = n + 1
    · subst h1; simp
    · by_cases h2 : n = m + 1
      · subst h2; simp
      · simp [h1, h2] at hqpos
  have hδMax : ∀ n : ℕ, (∑' m : ℕ, {m : ℕ | m ≠ n ∧ (n : ℝ) < (m : ℝ)}.indicator
      (fun m ↦ q n m * ((m : ℝ) - (n : ℝ))) m) ≤ lam := fun n ↦ by
    have hsingle : ∀ m : ℕ, m ≠ n + 1 → {m : ℕ | m ≠ n ∧ (n : ℝ) < (m : ℝ)}.indicator
        (fun m ↦ q n m * ((m : ℝ) - (n : ℝ))) m = 0 := fun m hm ↦ by
      by_cases hmem : m ∈ {m : ℕ | m ≠ n ∧ (n : ℝ) < (m : ℝ)}
      · have hmn : n < m := Nat.cast_lt.mp hmem.2
        rw [Set.indicator_of_mem hmem]; simp [q, mm1Rates_apply, hm, show n ≠ m + 1 by omega]
      · rw [Set.indicator_of_notMem hmem]
    rw [tsum_eq_single (n + 1) hsingle,
      Set.indicator_of_mem (⟨by omega, by exact_mod_cast Nat.lt_succ_self n⟩ :
        n + 1 ∈ {m : ℕ | m ≠ n ∧ (n : ℝ) < (m : ℝ)})]
    simp [q, mm1Rates_apply]
  have hdrift_B : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) →
      ctmcDrift q (fun k : ℕ ↦ (k : ℝ)) n ≤ -(mu - lam) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.cast_pos.mp hn).ne'
    rw [ctmcDrift_mm1Rates_natCast_succ]; linarith
  have htail := measureReal_gt_le_of_ctmcDrift hq hπ (fun _ ↦ Nat.cast_nonneg _)
    zero_le_one hlam.le le_rfl (sub_pos.mpr hmu_gt) hvMax hδMax hdrift_B
  have hmean := tsum_mul_le_of_ctmcDrift hq hπ (fun _ ↦ Nat.cast_nonneg _)
    zero_le_one hlam.le le_rfl (sub_pos.mpr hmu_gt) hvMax hδMax hdrift_B
  have hratio : lam / (lam + (mu - lam)) = lam / mu := by rw [add_sub_cancel]
  exact ⟨fun k ↦ by simpa [hratio] using htail k, hmean.1, by simpa using hmean.2,
    tendsto_tvDist_ctmcSemigroup_of_invariant_of_exitRate_lt hq
      ⟨0, by rw [exitRate_mm1Rates_zero]; linarith⟩ hπ⟩

/-- Concrete `[Nontrivial]` infinite-state instantiation at arrival rate `1` and service rate `3`.
-/
theorem exists_infinite_mm1_witness :
    Infinite ℕ ∧ Nontrivial ℕ ∧
      ∃ π : Measure ℕ, IsProbabilityMeasure π ∧
        (unifKernel (mm1Rates 1 3) 4).Invariant π ∧
        (∀ k : ℕ, π.real {n : ℕ | 2 * (k : ℝ) < (n : ℝ)} ≤ (1 / 3 : ℝ) ^ (k + 1)) ∧
        ∑' n : ℕ, π.real {n} * (n : ℝ) ≤ 1 := by
  have h := mm1Rates_ergodic_and_hajek_bounds (lam := 1) (mu := 3) (by norm_num) (by norm_num)
  obtain ⟨π, ⟨hprob, hinv⟩, -⟩ := h.2.1
  have hbounds := h.2.2 π hinv
  rw [show (1 : ℝ) + 3 = 4 by norm_num] at hinv
  refine ⟨inferInstance, inferInstance, π, hprob, hinv, fun k ↦ by simpa using hbounds.1 k,
    hbounds.2.2.1.trans_eq (by norm_num)⟩

/-- Non-tautology witness: the pure-birth kernel on `ℕ` with unbounded rate `q n (n + 1) = n + 1`
is not uniformizable at any finite clock rate $\Lambda \in \mathbb{R}$. -/
theorem exists_not_isUniformizableRate_nat :
    ∃ q : ℕ → ℕ → ℝ, HasNonnegOffDiag q ∧ ∀ Λ : ℝ, ¬ IsUniformizableRate q Λ := by
  let q : ℕ → ℕ → ℝ := fun n m ↦ if m = n + 1 then (n : ℝ) + 1 else 0
  refine ⟨q, fun n m _ ↦ by dsimp only [q]; split_ifs <;> positivity, fun Λ hΛ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt Λ
  have hexit : exitRate q N = (N : ℝ) + 1 := by
    rw [exitRate_apply, tsum_eq_single (N + 1)]
    · simp [q]
    · intro m hm; rcases eq_or_ne m N with rfl | hmn <;> simp [q, hm]
  linarith [hΛ.exitRate_le N]

end ErgodicTVAndWitnesses

end ProbabilityTheory
