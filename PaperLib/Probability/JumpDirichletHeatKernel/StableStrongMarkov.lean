module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableMarkovFiltration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.Floor

/-!
# Strong Markov Property and Quasi-Left-Continuity for Canonical Stable Paths

This module establishes stopping times, the fixed-time and bounded-shift Strong Markov properties,
and Blumenthal–Getoor resolvent quasi-left-continuity for the canonical isotropic
$\alpha$-stable (and Brownian, $\alpha = 2$) path process.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Function

namespace ProbabilityTheory

@[expose] public section

section StoppingTimes

/-- A random time `τ : StablePathSpace d → ℝ≥0∞` is a stopping time with respect to
`stableFiltration d α` if `{τ < ofReal s} ∈ ℱ_s` for all `s > 0`. -/
def IsStableStoppingTime (d : ℕ) (α : ℝ) (τ : StablePathSpace d → ℝ≥0∞) : Prop :=
  ∀ s : ℝ, 0 < s → MeasurableSet[stableFiltration d α s] {ω | τ ω < ENNReal.ofReal s}

/-- Definitional unfolding of `IsStableStoppingTime`. -/
lemma isStableStoppingTime_iff (d : ℕ) (α : ℝ) (τ : StablePathSpace d → ℝ≥0∞) :
    IsStableStoppingTime d α τ ↔
      ∀ s : ℝ, 0 < s → MeasurableSet[stableFiltration d α s] {ω | τ ω < ENNReal.ofReal s} :=
  Iff.rfl

/-- An event `E` belongs to the stopped $\sigma$-algebra $\mathcal{F}_\tau$ if
`E ∩ {τ < ofReal s} ∈ ℱ_s` for all `s > 0`. -/
def IsStableStoppedEvent (d : ℕ) (α : ℝ) (τ : StablePathSpace d → ℝ≥0∞)
    (E : Set (StablePathSpace d)) : Prop :=
  ∀ s : ℝ, 0 < s → MeasurableSet[stableFiltration d α s] (E ∩ {ω | τ ω < ENNReal.ofReal s})

/-- Definitional unfolding of `IsStableStoppedEvent`. -/
lemma isStableStoppedEvent_iff (d : ℕ) (α : ℝ) (τ : StablePathSpace d → ℝ≥0∞)
    (E : Set (StablePathSpace d)) :
    IsStableStoppedEvent d α τ E ↔
      ∀ s : ℝ, 0 < s →
        MeasurableSet[stableFiltration d α s] (E ∩ {ω | τ ω < ENNReal.ofReal s}) :=
  Iff.rfl

lemma IsStableStoppingTime.measurable {d : ℕ} {α : ℝ} {τ : StablePathSpace d → ℝ≥0∞}
    (hτ : IsStableStoppingTime d α τ) : Measurable τ := by
  refine measurable_of_Iio fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrtop : r = ⊤
    · subst hrtop
      have heq : τ ⁻¹' Iio ⊤ = ⋃ n : ℕ, {ω | τ ω < ENNReal.ofReal ((n : ℝ) + 1)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := exists_nat_gt (τ ω).toReal
          refine ⟨n, ?_⟩
          change τ ω < ENNReal.ofReal ((n : ℝ) + 1)
          rw [← ENNReal.ofReal_toReal hlt.ne]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
        · rintro ⟨n, hn⟩
          exact lt_trans hn ENNReal.ofReal_lt_top
      rw [heq]
      exact MeasurableSet.iUnion fun n ↦
        stableFiltration_le d α ((n : ℝ) + 1) _ (hτ ((n : ℝ) + 1) (by positivity))
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      have heq : τ ⁻¹' Iio r = {ω | τ ω < ENNReal.ofReal r.toReal} := by
        ext ω; simp [ENNReal.ofReal_toReal hrtop]
      rw [heq]
      exact stableFiltration_le d α r.toReal _ (hτ r.toReal hr_pos)

lemma IsStableStoppingTime.measurableSet_Ico {d : ℕ} {α : ℝ} {τ : StablePathSpace d → ℝ≥0∞}
    (hτ : IsStableStoppingTime d α τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    MeasurableSet[stableFiltration d α b]
      {ω | ENNReal.ofReal a ≤ τ ω ∧ τ ω < ENNReal.ofReal b} := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have heq : {ω | ENNReal.ofReal 0 ≤ τ ω ∧ τ ω < ENNReal.ofReal b} =
        {ω | τ ω < ENNReal.ofReal b} := by
      ext ω; simp
    rw [heq]
    exact hτ b hb
  · have heq : {ω | ENNReal.ofReal a ≤ τ ω ∧ τ ω < ENNReal.ofReal b} =
        {ω | τ ω < ENNReal.ofReal b} \ {ω | τ ω < ENNReal.ofReal a} := by
      ext ω; simp [not_lt, and_comm]
    rw [heq]
    exact (hτ b hb).diff (stableFiltration_mono d α hab.le _ (hτ a ha_pos))

lemma IsStableStoppingTime.measurableSet_le_plus {d : ℕ} {α : ℝ} {τ : StablePathSpace d → ℝ≥0∞}
    (hτ : IsStableStoppingTime d α τ) {s : ℝ} (hs : 0 ≤ s) :
    MeasurableSet[stableFiltrationPlus d α s] {ω | τ ω ≤ ENNReal.ofReal s} := by
  rw [measurableSet_stableFiltrationPlus_iff]
  intro r hr
  have hsub : 0 < r - s := sub_pos.mpr hr
  have heq : {ω | τ ω ≤ ENNReal.ofReal s} =
      ⋂ n : ℕ, {ω | τ ω < ENNReal.ofReal (s + (r - s) / ((n : ℝ) + 2))} := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro hle n
      exact lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
        (lt_add_of_pos_right s (by positivity)))
    · intro hlt
      change τ ω ≤ ENNReal.ofReal s
      by_contra hgt
      rw [not_le] at hgt
      by_cases htop : τ ω = ⊤
      · exact absurd (hlt 0) (by simp [htop])
      · have hreal : s < (τ ω).toReal := by
          have h1 := ENNReal.toReal_strict_mono htop hgt
          rwa [ENNReal.toReal_ofReal hs] at h1
        obtain ⟨n, hn⟩ := exists_nat_gt ((r - s) / ((τ ω).toReal - s))
        have hlt_n := hlt n
        have hsmall : s + (r - s) / ((n : ℝ) + 2) < (τ ω).toReal := by
          have hpos : 0 < (τ ω).toReal - s := sub_pos.mpr hreal
          have hden : (r - s) / ((τ ω).toReal - s) < (n : ℝ) + 2 := by linarith
          have hdiv : (r - s) / ((n : ℝ) + 2) < (τ ω).toReal - s := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ hpos).mp hden
            linarith
          linarith
        have hle_n : ENNReal.ofReal (s + (r - s) / ((n : ℝ) + 2)) < τ ω := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hs hreal)).mpr hsmall
        exact not_lt.mpr hle_n.le hlt_n
  rw [heq]
  refine @MeasurableSet.iInter _ _ (stableFiltration d α r) _ _ fun n ↦ ?_
  have hle_r : s + (r - s) / ((n : ℝ) + 2) ≤ r := by
    have hdiv : (r - s) / ((n : ℝ) + 2) ≤ r - s :=
      div_le_self hsub.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  exact stableFiltration_mono d α hle_r _
    (hτ (s + (r - s) / ((n : ℝ) + 2)) (by positivity))

lemma IsStableStoppingTime.measurableSet_gt_plus {d : ℕ} {α : ℝ} {τ : StablePathSpace d → ℝ≥0∞}
    (hτ : IsStableStoppingTime d α τ) {s : ℝ} (hs : 0 ≤ s) :
    MeasurableSet[stableFiltrationPlus d α s] {ω | ENNReal.ofReal s < τ ω} := by
  have heq : {ω | ENNReal.ofReal s < τ ω} = {ω | τ ω ≤ ENNReal.ofReal s}ᶜ := by
    ext ω; simp [not_le]
  rw [heq]
  exact (hτ.measurableSet_le_plus hs).compl

lemma IsStableStoppingTime.min_const {d : ℕ} {α : ℝ} {τ : StablePathSpace d → ℝ≥0∞}
    (hτ : IsStableStoppingTime d α τ) (M : ℝ) :
    IsStableStoppingTime d α (fun ω ↦ min (τ ω) (ENNReal.ofReal M)) := by
  intro s hs
  by_cases hM : M < s
  · have heq : {ω | min (τ ω) (ENNReal.ofReal M) < ENNReal.ofReal s} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (min_le_right _ _) ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hM)
    rw [heq]
    exact @MeasurableSet.univ _ (stableFiltration d α s)
  · push Not at hM
    have heq : {ω | min (τ ω) (ENNReal.ofReal M) < ENNReal.ofReal s} =
        {ω | τ ω < ENNReal.ofReal s} := by
      ext ω
      have hnot : ¬ ENNReal.ofReal M < ENNReal.ofReal s :=
        not_lt.mpr (ENNReal.ofReal_le_ofReal hM)
      simp [min_lt_iff, hnot]
    rw [heq]
    exact hτ s hs

lemma IsStableStoppingTime.iSup {d : ℕ} {α : ℝ} {σ : ℕ → StablePathSpace d → ℝ≥0∞}
    (hσ : ∀ i, IsStableStoppingTime d α (σ i)) :
    IsStableStoppingTime d α (fun ω ↦ ⨆ i, σ i ω) := by
  intro s hs
  have heq : {ω | (⨆ i, σ i ω) < ENNReal.ofReal s} =
      ⋃ m : ℕ, ⋂ i : ℕ, {ω | σ i ω < ENNReal.ofReal (s * ((m : ℝ) + 1) / ((m : ℝ) + 2))} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hlt
      have htop : (⨆ i, σ i ω) ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
      have hreal : (⨆ i, σ i ω).toReal < s := by
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal hs.le] at h1
      have hgap : 0 < s - (⨆ i, σ i ω).toReal := sub_pos.mpr hreal
      obtain ⟨m, hm⟩ := exists_nat_gt (s / (s - (⨆ i, σ i ω).toReal))
      refine ⟨m, fun i ↦ ?_⟩
      have hlt_r : (⨆ j, σ j ω).toReal < s * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
        have h1 : s / ((m : ℝ) + 2) < s - (⨆ j, σ j ω).toReal := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hgap).mp (lt_trans hm (by linarith : (m : ℝ) < (m : ℝ) + 2))
          linarith
        have h3 : s * ((m : ℝ) + 1) / ((m : ℝ) + 2) = s - s / ((m : ℝ) + 2) := by
          field_simp; ring
        linarith
      have hlt_sup : (⨆ j, σ j ω) < ENNReal.ofReal (s * ((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_r
      exact lt_of_le_of_lt (le_iSup (fun j ↦ σ j ω) i) hlt_sup
    · rintro ⟨m, hm⟩
      have hle : (⨆ i, σ i ω) ≤ ENNReal.ofReal (s * ((m : ℝ) + 1) / ((m : ℝ) + 2)) :=
        iSup_le fun i ↦ (hm i).le
      have hlt_s : s * ((m : ℝ) + 1) / ((m : ℝ) + 2) < s := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hlt_s)
  rw [heq]
  refine @MeasurableSet.iUnion _ _ (stableFiltration d α s) _ _ fun m ↦
    @MeasurableSet.iInter _ _ (stableFiltration d α s) _ _ fun i ↦ ?_
  have hr_pos : 0 < s * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
  have hr_le : s * ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact stableFiltration_mono d α hr_le _ (hσ i _ hr_pos)

/-- For any stopping time `τ`, the stopped position `{τ < ofReal s}.indicator (X (τ.toReal))` is
$\mathcal{F}_s$-measurable for every $s > 0$. -/
lemma IsStableStoppingTime.measurable_eval_indicator {d : ℕ} {α : ℝ}
    {τ : StablePathSpace d → ℝ≥0∞} (hτ : IsStableStoppingTime d α τ) {s : ℝ} (hs : 0 < s) :
    Measurable[stableFiltration d α s]
      ({ω | τ ω < ENNReal.ofReal s}.indicator
        (fun ω ↦ stablePathEval d α (τ ω).toReal ω)) := by
  let approx : ℕ → StablePathSpace d → EuclideanSpace ℝ (Fin d) := fun n ω ↦
    ∑ k : Fin (2 ^ n),
      {ω | ENNReal.ofReal ((k : ℝ) * s / (2 : ℝ) ^ n) ≤ τ ω ∧
        τ ω < ENNReal.ofReal (((k : ℝ) + 1) * s / (2 : ℝ) ^ n)}.indicator
        (fun ω ↦ stablePathEval d α (((k : ℝ) + 1) * s / (2 : ℝ) ^ n) ω) ω
  have happrox_m : ∀ n, Measurable[stableFiltration d α s] (approx n) := by
    intro n
    refine Finset.measurable_sum (m := stableFiltration d α s) Finset.univ fun k _ ↦ ?_
    have ha : 0 ≤ (k : ℝ) * s / (2 : ℝ) ^ n := by positivity
    have hab : (k : ℝ) * s / (2 : ℝ) ^ n < ((k : ℝ) + 1) * s / (2 : ℝ) ^ n := by
      gcongr; linarith
    have hb_le : ((k : ℝ) + 1) * s / (2 : ℝ) ^ n ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      nlinarith
    have hset : MeasurableSet[stableFiltration d α s]
        {ω | ENNReal.ofReal ((k : ℝ) * s / (2 : ℝ) ^ n) ≤ τ ω ∧
          τ ω < ENNReal.ofReal (((k : ℝ) + 1) * s / (2 : ℝ) ^ n)} :=
      stableFiltration_mono d α hb_le _ (hτ.measurableSet_Ico ha hab)
    exact (measurable_stablePathEval_filtration d α (le_trans ha hab.le) hb_le).indicator hset
  have hlim : ∀ ω : StablePathSpace d,
      Tendsto (fun n ↦ approx n ω) atTop
        (𝓝 ({ω | τ ω < ENNReal.ofReal s}.indicator
          (fun ω ↦ stablePathEval d α (τ ω).toReal ω) ω)) := by
    intro ω
    by_cases hlt : τ ω < ENNReal.ofReal s
    · rw [Set.indicator_of_mem hlt]
      have htop : τ ω ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
      have ht_nn : 0 ≤ (τ ω).toReal := ENNReal.toReal_nonneg
      have ht_lt : (τ ω).toReal < s := by
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal hs.le] at h1
      let kIdx : ℕ → ℕ := fun n ↦ ⌊(2 : ℝ) ^ n * (τ ω).toReal / s⌋₊
      have hk_lt : ∀ n, kIdx n < 2 ^ n := fun n ↦ by
        have h1 : (2 : ℝ) ^ n * (τ ω).toReal / s < (2 : ℝ) ^ n := by
          rw [div_lt_iff₀ hs]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        exact (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast h1)
      let tSeq : ℕ → ℝ := fun n ↦ ((kIdx n : ℝ) + 1) * s / (2 : ℝ) ^ n
      have happrox_eq : ∀ n, approx n ω = stablePathEval d α (tSeq n) ω := by
        intro n
        let k₀ : Fin (2 ^ n) := ⟨kIdx n, hk_lt n⟩
        have hlo : (k₀ : ℝ) * s / (2 : ℝ) ^ n ≤ (τ ω).toReal := by
          rw [div_le_iff₀ (by positivity)]
          have hfl := Nat.floor_le (a := (2 : ℝ) ^ n * (τ ω).toReal / s) (by positivity)
          have hfl' := (le_div_iff₀ hs).mp hfl
          linarith
        have hhi : (τ ω).toReal < ((k₀ : ℝ) + 1) * s / (2 : ℝ) ^ n := by
          rw [lt_div_iff₀ (by positivity)]
          have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (τ ω).toReal / s)
          have hfl' := (div_lt_iff₀ hs).mp hfl
          linarith
        have hmem0 : ENNReal.ofReal ((k₀ : ℝ) * s / (2 : ℝ) ^ n) ≤ τ ω ∧
            τ ω < ENNReal.ofReal (((k₀ : ℝ) + 1) * s / (2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_toReal htop]
          exact ⟨ENNReal.ofReal_le_ofReal hlo,
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hhi⟩
        dsimp only [approx]
        rw [Finset.sum_eq_single k₀]
        · rw [Set.indicator_of_mem hmem0]
        · intro k _ hkne
          refine Set.indicator_of_notMem (fun hmem ↦ hkne ?_) _
          have hlt_or : k.val < k₀.val ∨ k₀.val < k.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hkne)
          rcases hlt_or with hk1 | hk2
          · have hle : ((k : ℝ) + 1) * s / (2 : ℝ) ^ n ≤ (k₀ : ℝ) * s / (2 : ℝ) ^ n := by
              gcongr; exact_mod_cast Nat.succ_le_of_lt hk1
            exact False.elim (not_lt.mpr (le_trans (ENNReal.ofReal_le_ofReal hle) hmem0.1) hmem.2)
          · have hle : ((k₀ : ℝ) + 1) * s / (2 : ℝ) ^ n ≤ (k : ℝ) * s / (2 : ℝ) ^ n := by
              gcongr; exact_mod_cast Nat.succ_le_of_lt hk2
            exact False.elim (not_lt.mpr (le_trans (ENNReal.ofReal_le_ofReal hle) hmem.1) hmem0.2)
        · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
      simp_rw [happrox_eq]
      have ht_ge : ∀ n, (τ ω).toReal ≤ tSeq n := fun n ↦ by
        dsimp only [tSeq, kIdx]
        rw [le_div_iff₀ (by positivity)]
        have hfl := (Nat.lt_floor_add_one ((2 : ℝ) ^ n * (τ ω).toReal / s)).le
        have hfl' := (div_le_iff₀ hs).mp hfl
        linarith
      have ht_le : ∀ n, tSeq n ≤ (τ ω).toReal + s / (2 : ℝ) ^ n := fun n ↦ by
        dsimp only [tSeq, kIdx]
        have hfl := Nat.floor_le (a := (2 : ℝ) ^ n * (τ ω).toReal / s) (by positivity)
        have h1 : (kIdx n : ℝ) * s / (2 : ℝ) ^ n ≤ (τ ω).toReal := by
          rw [div_le_iff₀ (by positivity)]
          linarith [(le_div_iff₀ hs).mp hfl]
        have h2 : ((kIdx n : ℝ) + 1) * s / (2 : ℝ) ^ n =
            (kIdx n : ℝ) * s / (2 : ℝ) ^ n + s / (2 : ℝ) ^ n := by ring
        linarith
      have ht_lim : Tendsto tSeq atTop (𝓝 (τ ω).toReal) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ht_ge ht_le
        have hdiv : Tendsto (fun n : ℕ ↦ s / (2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        simpa using tendsto_const_nhds.add hdiv
      have ht_within : Tendsto tSeq atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq ht_lim
          (Eventually.of_forall ht_ge)
      exact (continuousWithinAt_stablePathEval d α ω ht_nn).tendsto.comp ht_within
    · rw [Set.indicator_of_notMem hlt]
      have hzero : ∀ n, approx n ω = 0 := fun n ↦ by
        refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hmem ↦ hlt ?_) _
        have hb_le : ((k : ℝ) + 1) * s / (2 : ℝ) ^ n ≤ s := by
          rw [div_le_iff₀ (by positivity)]
          have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt k.isLt
          nlinarith
        exact lt_of_lt_of_le hmem.2 (ENNReal.ofReal_le_ofReal hb_le)
      simp [hzero]
  exact @measurable_of_tendsto_metrizable _ _ (stableFiltration d α s) _ _ _ _ _ _
    happrox_m (tendsto_pi_nhds.mpr hlim)

end StoppingTimes

section StrongMarkov

private lemma pairwise_disjoint_stoppingInterval {d N : ℕ} {τ : StablePathSpace d → ℝ≥0∞}
    {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on fun k : Fin N ↦
      {ω : StablePathSpace d | ENNReal.ofReal ((k : ℝ) * δ) ≤ τ ω ∧
        τ ω < ENNReal.ofReal (((k : ℝ) + 1) * δ)}) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((k₁ : ℝ) + 1) * δ ≤ (k₂ : ℝ) * δ := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    exact not_lt.mpr (le_trans (ENNReal.ofReal_le_ofReal hle) h2.1) h1.2
  · have hle : ((k₂ : ℝ) + 1) * δ ≤ (k₁ : ℝ) * δ := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    exact not_lt.mpr (le_trans (ENNReal.ofReal_le_ofReal hle) h1.1) h2.2

/-- Fixed-time Strong Markov property for every stopping time `τ`, every $t > 0$, and every Borel
target set `B`. -/
theorem stablePathMeasure_strongMarkov_fixedTime {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) {τ : StablePathSpace d → ℝ≥0∞} (hτ : IsStableStoppingTime d α τ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} =
      ∫ ω in {ω | τ ω < ENNReal.ofReal t},
        (∫ y in B, isotropicStableKernel d α (t - (τ ω).toReal)
          (stablePathEval d α (τ ω).toReal ω) y) ∂(stablePathMeasure d α x) := by
  let μ := stablePathMeasure d α x
  let N : ℕ → ℕ := fun n ↦ 2 ^ (n + 1) - 1
  let δ : ℕ → ℝ := fun n ↦ t / (2 : ℝ) ^ (n + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  let Cset : ∀ n, Fin (N n) → Set (StablePathSpace d) := fun n k ↦
    {ω | ENNReal.ofReal ((k : ℝ) * δ n) ≤ τ ω ∧ τ ω < ENNReal.ofReal (((k : ℝ) + 1) * δ n)}
  have hN_pos : ∀ n, 1 ≤ 2 ^ (n + 1) := fun n ↦ Nat.one_le_pow (n + 1) 2 (by norm_num)
  have hb_lt_t : ∀ (n : ℕ) (k : Fin (N n)), ((k : ℝ) + 1) * δ n < t := by
    intro n k
    have hk : k.val + 1 < 2 ^ (n + 1) := by have := k.isLt; dsimp [N] at this; omega
    have hkR : (k : ℝ) + 1 < (2 : ℝ) ^ (n + 1) := by exact_mod_cast hk
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hC_meas : ∀ (n : ℕ) (k : Fin (N n)),
      MeasurableSet[stableFiltration d α (((k : ℝ) + 1) * δ n)] (Cset n k) := fun n k ↦
    hτ.measurableSet_Ico (by positivity) (by gcongr; linarith)
  have hC_disj : ∀ n, Pairwise (Disjoint on Cset n) := fun n ↦
    pairwise_disjoint_stoppingInterval (hδ_pos n)
  have hC_union : ∀ n, (⋃ k : Fin (N n), Cset n k) =
      {ω | τ ω < ENNReal.ofReal (t - δ n)} := by
    intro n
    have htop_eq : ((N n : ℝ)) * δ n = t - δ n := by
      have hcast : (N n : ℝ) = (2 : ℝ) ^ (n + 1) - 1 := by
        have h1 := hN_pos n
        dsimp only [N]
        rw [Nat.cast_sub h1]; push_cast; rfl
      rw [hcast]; dsimp only [δ]; field_simp
    ext ω
    simp only [Set.mem_iUnion, Cset]
    constructor
    · rintro ⟨k, -, hhi⟩
      have hk : ((k : ℝ) + 1) * δ n ≤ t - δ n := by
        rw [← htop_eq]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      exact lt_of_lt_of_le hhi (ENNReal.ofReal_le_ofReal hk)
    · intro hlt
      have htop : τ ω ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
      have ht_gap : 0 < t - δ n := by
        dsimp only [δ]
        have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) :=
          one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero n)
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        nlinarith
      have hreal : (τ ω).toReal < t - δ n := by
        have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
        rwa [ENNReal.toReal_ofReal ht_gap.le] at h1
      let k₀ : ℕ := ⌊(τ ω).toReal / δ n⌋₊
      have hk₀_lt : k₀ < N n := by
        have hdiv : (τ ω).toReal / δ n < (N n : ℝ) := by
          rw [div_lt_iff₀ (hδ_pos n), htop_eq]; exact hreal
        exact (Nat.floor_lt (by positivity)).mpr hdiv
      refine ⟨⟨k₀, hk₀_lt⟩, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfl := Nat.floor_le (a := (τ ω).toReal / δ n) (by positivity)
        exact (le_div_iff₀ (hδ_pos n)).mp hfl
      · rw [← ENNReal.ofReal_toReal htop]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hfl := Nat.lt_floor_add_one ((τ ω).toReal / δ n)
        exact (div_lt_iff₀ (hδ_pos n)).mp hfl
  let F : ℕ → StablePathSpace d → ℝ := fun n ω ↦
    ∑ k : Fin (N n), (Cset n k).indicator
      (fun ω ↦ ∫ y in B, isotropicStableKernel d α (t - ((k : ℝ) + 1) * δ n)
        (stablePathEval d α (((k : ℝ) + 1) * δ n) ω) y) ω
  have hstep : ∀ n,
      μ.real {ω | τ ω < ENNReal.ofReal (t - δ n) ∧ stablePathEval d α t ω ∈ B} =
        ∫ ω, F n ω ∂μ := by
    intro n
    have hset_eq : {ω | τ ω < ENNReal.ofReal (t - δ n) ∧ stablePathEval d α t ω ∈ B} =
        ⋃ k : Fin (N n), (Cset n k ∩ {ω | stablePathEval d α t ω ∈ B}) := by
      rw [← Set.iUnion_inter, hC_union n]; rfl
    rw [hset_eq, measureReal_iUnion_fintype (μ := μ)
      (f := fun k : Fin (N n) ↦ Cset n k ∩ {ω | stablePathEval d α t ω ∈ B})
      (fun k₁ k₂ hne ↦ (hC_disj n hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun k ↦ (stableFiltration_le d α _ _ (hC_meas n k)).inter
        (measurable_stablePathEval d α t hB))]
    have hterm_eq : ∀ k : Fin (N n),
        μ.real (Cset n k ∩ {ω | stablePathEval d α t ω ∈ B}) =
          ∫ ω, (Cset n k).indicator
            (fun ω ↦ ∫ y in B, isotropicStableKernel d α (t - ((k : ℝ) + 1) * δ n)
              (stablePathEval d α (((k : ℝ) + 1) * δ n) ω) y) ω ∂μ := by
      intro k
      have hb_nn : 0 ≤ ((k : ℝ) + 1) * δ n := by positivity
      have hrem : 0 < t - ((k : ℝ) + 1) * δ n := sub_pos.mpr (hb_lt_t n k)
      have hmk := stablePathMeasure_markov_set hα0 hα2 hb_nn hrem (hC_meas n k) hB x
      rw [add_sub_cancel] at hmk
      rw [hmk, integral_indicator (stableFiltration_le d α _ _ (hC_meas n k))]
    simp_rw [hterm_eq]
    rw [← integral_finsetSum]
    intro k _
    have hm := ((measurable_setIntegral_isotropicStableKernel (t := t - ((k : ℝ) + 1) * δ n)
      (B := B) hα0 hα2).comp
      (measurable_stablePathEval d α (((k : ℝ) + 1) * δ n))).indicator
      (stableFiltration_le d α _ _ (hC_meas n k))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ Cset n k
    · rw [Set.indicator_of_mem hω,
        Real.norm_of_nonneg (setIntegral_isotropicStableKernel_nonneg α _ B _)]
      exact setIntegral_isotropicStableKernel_le_one hα0 hα2 (sub_pos.mpr (hb_lt_t n k)) B _
    · simp [hω]
  have hLHS_lim : Tendsto (fun n ↦
      μ.real {ω | τ ω < ENNReal.ofReal (t - δ n) ∧ stablePathEval d α t ω ∈ B})
      atTop (𝓝 (μ.real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B})) := by
    have hmono : Monotone (fun n ↦
        {ω | τ ω < ENNReal.ofReal (t - δ n) ∧ stablePathEval d α t ω ∈ B}) := by
      intro m n hmn ω hω
      refine ⟨lt_of_lt_of_le hω.1 (ENNReal.ofReal_le_ofReal ?_), hω.2⟩
      dsimp only [δ]
      have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hmn 1)
      have : t / (2 : ℝ) ^ (n + 1) ≤ t / (2 : ℝ) ^ (m + 1) :=
        div_le_div_of_nonneg_left ht.le (by positivity) this
      linarith
    have hunion : (⋃ n, {ω | τ ω < ENNReal.ofReal (t - δ n) ∧ stablePathEval d α t ω ∈ B}) =
        {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hlt, hmem⟩
        exact ⟨lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal (sub_le_self t (hδ_pos n).le)), hmem⟩
      · rintro ⟨hlt, hmem⟩
        have htop : τ ω ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
        have hreal : (τ ω).toReal < t := by
          have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
          rwa [ENNReal.toReal_ofReal ht.le] at h1
        have hdiv : Tendsto δ atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
              (tendsto_add_atTop_nat 1))
        have hev := (Metric.tendsto_nhds.mp hdiv) (t - (τ ω).toReal) (sub_pos.mpr hreal)
        obtain ⟨n, hn⟩ := hev.exists
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hn
        refine ⟨n, ?_, hmem⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := τ ω)])).mpr
          (by linarith)
    rw [← hunion]
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
  have hRHS_lim : Tendsto (fun n ↦ ∫ ω, F n ω ∂μ) atTop
      (𝓝 (∫ ω in {ω | τ ω < ENNReal.ofReal t},
        (∫ y in B, isotropicStableKernel d α (t - (τ ω).toReal)
          (stablePathEval d α (τ ω).toReal ω) y) ∂μ)) := by
    rw [← integral_indicator (stableFiltration_le d α t _ (hτ t ht))]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Finset.measurable_sum (Finset.univ : Finset (Fin (N n))) fun k _ ↦
        ((measurable_setIntegral_isotropicStableKernel (t := t - ((k : ℝ) + 1) * δ n)
          (B := B) hα0 hα2).comp
          (measurable_stablePathEval d α (((k : ℝ) + 1) * δ n))).indicator
          (stableFiltration_le d α _ _ (hC_meas n k))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (ae_of_all _ fun ω ↦ ?_)
    · by_cases hmem : ∃ k : Fin (N n), ω ∈ Cset n k
      · obtain ⟨k₀, hk₀⟩ := hmem
        have hFeq : F n ω = ∫ y in B, isotropicStableKernel d α (t - ((k₀ : ℝ) + 1) * δ n)
            (stablePathEval d α (((k₀ : ℝ) + 1) * δ n) ω) y := by
          dsimp only [F]
          rw [Finset.sum_eq_single k₀]
          · rw [Set.indicator_of_mem hk₀]
          · intro k _ hkne
            exact Set.indicator_of_notMem
              (fun hk ↦ Set.disjoint_left.mp (hC_disj n hkne) hk hk₀) _
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        rw [hFeq, Real.norm_of_nonneg (setIntegral_isotropicStableKernel_nonneg α _ B _)]
        exact setIntegral_isotropicStableKernel_le_one hα0 hα2 (sub_pos.mpr (hb_lt_t n k₀)) B _
      · push Not at hmem
        have hzero : F n ω = 0 := Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hmem k) _
        simp [hzero]
    · by_cases hlt : τ ω < ENNReal.ofReal t
      · rw [Set.indicator_of_mem hlt]
        have htop : τ ω ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
        have hreal : (τ ω).toReal < t := by
          have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
          rwa [ENNReal.toReal_ofReal ht.le] at h1
        have hrem : 0 < t - (τ ω).toReal := sub_pos.mpr hreal
        have hdiv : Tendsto δ atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
              (tendsto_add_atTop_nat 1))
        let bSeq : ℕ → ℝ := fun n ↦ ((⌊(τ ω).toReal / δ n⌋₊ : ℝ) + 1) * δ n
        have hb_ge : ∀ n, (τ ω).toReal ≤ bSeq n := fun n ↦ by
          dsimp only [bSeq]
          have hfl := (Nat.lt_floor_add_one ((τ ω).toReal / δ n)).le
          exact (div_le_iff₀ (hδ_pos n)).mp hfl
        have hb_le : ∀ n, bSeq n ≤ (τ ω).toReal + δ n := fun n ↦ by
          dsimp only [bSeq]
          have hfl := Nat.floor_le (a := (τ ω).toReal / δ n) (by positivity)
          have h1 := (le_div_iff₀ (hδ_pos n)).mp hfl
          linarith
        have hb_lim : Tendsto bSeq atTop (𝓝 (τ ω).toReal) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add hdiv) hb_ge hb_le
        have hb_within : Tendsto bSeq atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within bSeq hb_lim
            (Eventually.of_forall hb_ge)
        have hX_lim : Tendsto (fun n ↦ stablePathEval d α (bSeq n) ω) atTop
            (𝓝 (stablePathEval d α (τ ω).toReal ω)) :=
          (continuousWithinAt_stablePathEval d α ω ENNReal.toReal_nonneg).tendsto.comp hb_within
        have hrem_lim : Tendsto (fun n ↦ t - bSeq n) atTop (𝓝 (t - (τ ω).toReal)) :=
          tendsto_const_nhds.sub hb_lim
        have hL1 : Tendsto (fun n ↦ ∫ y,
            |isotropicStableKernel d α (t - bSeq n) (stablePathEval d α (bSeq n) ω) y -
              isotropicStableKernel d α (t - (τ ω).toReal)
                (stablePathEval d α (τ ω).toReal ω) y|) atTop (𝓝 0) :=
          (tendsto_integral_abs_sub_isotropicStableKernel hα0 hα2 hrem
            (stablePathEval d α (τ ω).toReal ω)).comp (hrem_lim.prodMk_nhds hX_lim)
        have hF_ev : ∀ᶠ n in atTop,
            F n ω = ∫ y in B, isotropicStableKernel d α (t - bSeq n)
              (stablePathEval d α (bSeq n) ω) y := by
          filter_upwards [(Metric.tendsto_nhds.mp hdiv) (t - (τ ω).toReal) hrem] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hn
          have htop_eq : (N n : ℝ) * δ n = t - δ n := by
            have hcast : (N n : ℝ) = (2 : ℝ) ^ (n + 1) - 1 := by
              dsimp only [N]; rw [Nat.cast_sub (hN_pos n)]; push_cast; rfl
            rw [hcast]; dsimp only [δ]; field_simp
          have hk_lt : ⌊(τ ω).toReal / δ n⌋₊ < N n := by
            refine (Nat.floor_lt (by positivity)).mpr ?_
            rw [div_lt_iff₀ (hδ_pos n), htop_eq]; linarith
          let k₀ : Fin (N n) := ⟨⌊(τ ω).toReal / δ n⌋₊, hk_lt⟩
          have hk₀ : ω ∈ Cset n k₀ := by
            have hlo : ((k₀ : ℝ)) * δ n ≤ (τ ω).toReal :=
              (le_div_iff₀ (hδ_pos n)).mp
                (Nat.floor_le (a := (τ ω).toReal / δ n) (by positivity))
            have hhi : (τ ω).toReal < ((k₀ : ℝ) + 1) * δ n :=
              (div_lt_iff₀ (hδ_pos n)).mp (Nat.lt_floor_add_one ((τ ω).toReal / δ n))
            refine ⟨?_, ?_⟩
            · calc ENNReal.ofReal ((k₀ : ℝ) * δ n)
                  ≤ ENNReal.ofReal (τ ω).toReal := ENNReal.ofReal_le_ofReal hlo
                _ = τ ω := ENNReal.ofReal_toReal htop
            · calc τ ω = ENNReal.ofReal (τ ω).toReal := (ENNReal.ofReal_toReal htop).symm
                _ < ENNReal.ofReal (((k₀ : ℝ) + 1) * δ n) :=
                  (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hhi
          dsimp only [F]
          rw [Finset.sum_eq_single k₀]
          · rw [Set.indicator_of_mem hk₀]
          · intro k _ hkne
            exact Set.indicator_of_notMem
              (fun hk ↦ Set.disjoint_left.mp (hC_disj n hkne) hk hk₀) _
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        have hrem_ev : ∀ᶠ n in atTop, 0 < t - bSeq n := by
          filter_upwards [(Metric.tendsto_nhds.mp hdiv) (t - (τ ω).toReal) hrem] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hn
          linarith [hb_le n]
        rw [Metric.tendsto_nhds] at hL1 ⊢
        intro ε hε
        filter_upwards [hF_ev, hrem_ev, hL1 ε hε] with n hFn hrem_n hL1_n
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hL1_n
        rw [hFn, Real.dist_eq, ← integral_sub
          (integrable_isotropicStableKernel hα0 hα2 hrem_n _).integrableOn
          (integrable_isotropicStableKernel hα0 hα2 hrem _).integrableOn]
        calc
          |∫ y in B, (isotropicStableKernel d α (t - bSeq n) (stablePathEval d α (bSeq n) ω) y -
              isotropicStableKernel d α (t - (τ ω).toReal)
                (stablePathEval d α (τ ω).toReal ω) y)|
              ≤ ∫ y in B, |isotropicStableKernel d α (t - bSeq n)
                  (stablePathEval d α (bSeq n) ω) y -
                  isotropicStableKernel d α (t - (τ ω).toReal)
                    (stablePathEval d α (τ ω).toReal ω) y| := abs_integral_le_integral_abs
          _ ≤ ∫ y, |isotropicStableKernel d α (t - bSeq n) (stablePathEval d α (bSeq n) ω) y -
                isotropicStableKernel d α (t - (τ ω).toReal)
                  (stablePathEval d α (τ ω).toReal ω) y| :=
            setIntegral_le_integral
              (((integrable_isotropicStableKernel hα0 hα2 hrem_n _).sub
                (integrable_isotropicStableKernel hα0 hα2 hrem _)).abs)
              (ae_of_all _ fun _ ↦ abs_nonneg _)
          _ < ε := hL1_n
      · rw [Set.indicator_of_notMem hlt]
        have hzero : ∀ n, F n ω = 0 := fun n ↦ Finset.sum_eq_zero fun k _ ↦
          Set.indicator_of_notMem (fun (hmem : ω ∈ Cset n k) ↦ hlt
            (lt_of_lt_of_le hmem.2 (ENNReal.ofReal_le_ofReal (hb_lt_t n k).le))) _
        simp [hzero]
  exact tendsto_nhds_unique (by simpa only [← hstep] using hLHS_lim) hRHS_lim

/-- Bounded-shift Strong Markov property for a bounded stopping time $\tau \le M$, fixed shift
$r > 0$, bounded continuous `g`, and bounded $\mathcal{F}_\tau$-adapted `H`. -/
theorem stablePathMeasure_strongMarkov_shift_mul {d : ℕ} {α M r CH Cg : ℝ} (hα0 : 0 < α)
    (hα2 : α ≤ 2) (hM : 0 < M) (hr : 0 < r)
    {τ : StablePathSpace d → ℝ≥0∞} (hτ : IsStableStoppingTime d α τ)
    (hτ_le : ∀ ω, τ ω ≤ ENNReal.ofReal M)
    {H : StablePathSpace d → ℝ}
    (hH : ∀ s : ℝ, 0 < s → Measurable[stableFiltration d α s]
      ({ω | τ ω < ENNReal.ofReal s}.indicator H))
    (hHb : ∀ ω, ‖H ω‖ ≤ CH)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hgb : ∀ y, ‖g y‖ ≤ Cg)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, H ω * g (stablePathEval d α ((τ ω).toReal + r) ω) ∂(stablePathMeasure d α x) =
      ∫ ω, H ω * (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y)
        ∂(stablePathMeasure d α x) := by
  let μ := stablePathMeasure d α x
  let L : ℝ := M + 1
  have hL_pos : 0 < L := by positivity
  have hτ_lt : ∀ ω, τ ω < ENNReal.ofReal L := fun ω ↦
    lt_of_le_of_lt (hτ_le ω) ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (lt_add_one M))
  have hH_meas : Measurable H := by
    have heq : H = {ω | τ ω < ENNReal.ofReal L}.indicator H := by
      ext ω; rw [Set.indicator_of_mem (hτ_lt ω)]
    rw [heq]
    exact (hH L hL_pos).mono (stableFiltration_le d α L) le_rfl
  let δ : ℕ → ℝ := fun n ↦ L / (2 : ℝ) ^ n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  let Cset : ∀ n, Fin (2 ^ n) → Set (StablePathSpace d) := fun n k ↦
    {ω | ENNReal.ofReal ((k : ℝ) * δ n) ≤ τ ω ∧ τ ω < ENNReal.ofReal (((k : ℝ) + 1) * δ n)}
  have hC_meas : ∀ (n : ℕ) (k : Fin (2 ^ n)),
      MeasurableSet[stableFiltration d α (((k : ℝ) + 1) * δ n)] (Cset n k) := fun n k ↦
    hτ.measurableSet_Ico (by positivity) (by gcongr; linarith)
  have hC_disj : ∀ n, Pairwise (Disjoint on Cset n) := fun n ↦
    pairwise_disjoint_stoppingInterval (hδ_pos n)
  let τn : ℕ → StablePathSpace d → ℝ := fun n ω ↦ ((⌊(τ ω).toReal / δ n⌋₊ : ℝ) + 1) * δ n
  have hmem_k0 : ∀ (n : ℕ) (ω : StablePathSpace d),
      ∃ k₀ : Fin (2 ^ n), ω ∈ Cset n k₀ ∧ (((k₀ : ℝ) + 1) * δ n) = τn n ω := by
    intro n ω
    have htop : τ ω ≠ ⊤ := (lt_trans (hτ_lt ω) ENNReal.ofReal_lt_top).ne
    have hreal : (τ ω).toReal < L := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hτ_lt ω)
      rwa [ENNReal.toReal_ofReal hL_pos.le] at h1
    have hk_lt : ⌊(τ ω).toReal / δ n⌋₊ < 2 ^ n := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      rw [div_lt_iff₀ (hδ_pos n)]
      dsimp only [δ]
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ L (by positivity)]
      exact hreal
    refine ⟨⟨⌊(τ ω).toReal / δ n⌋₊, hk_lt⟩, ?_, rfl⟩
    have hlo : (⌊(τ ω).toReal / δ n⌋₊ : ℝ) * δ n ≤ (τ ω).toReal :=
      (le_div_iff₀ (hδ_pos n)).mp (Nat.floor_le (a := (τ ω).toReal / δ n) (by positivity))
    have hhi : (τ ω).toReal < ((⌊(τ ω).toReal / δ n⌋₊ : ℝ) + 1) * δ n :=
      (div_lt_iff₀ (hδ_pos n)).mp (Nat.lt_floor_add_one ((τ ω).toReal / δ n))
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal ((⌊(τ ω).toReal / δ n⌋₊ : ℝ) * δ n)
          ≤ ENNReal.ofReal (τ ω).toReal := ENNReal.ofReal_le_ofReal hlo
        _ = τ ω := ENNReal.ofReal_toReal htop
    · calc τ ω = ENNReal.ofReal (τ ω).toReal := (ENNReal.ofReal_toReal htop).symm
        _ < ENNReal.ofReal (((⌊(τ ω).toReal / δ n⌋₊ : ℝ) + 1) * δ n) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hhi
  let Pr : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∫ y, isotropicStableKernel d α r z y * g y
  have hPr_cont : Continuous Pr :=
    continuous_integral_isotropicStableKernel_mul hα0 hα2 hr hg.measurable hgb
  have hstep : ∀ n,
      ∫ ω, H ω * g (stablePathEval d α (τn n ω + r) ω) ∂μ =
        ∫ ω, H ω * Pr (stablePathEval d α (τn n ω) ω) ∂μ := by
    intro n
    have hL_sum : (fun ω ↦ H ω * g (stablePathEval d α (τn n ω + r) ω)) =
        fun ω ↦ ∑ k : Fin (2 ^ n), (Cset n k).indicator H ω *
          g (stablePathEval d α ((((k : ℝ) + 1) * δ n) + r) ω) := by
      ext ω
      obtain ⟨k₀, hk₀, htk₀⟩ := hmem_k0 n ω
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀, htk₀]
      · intro k _ hkne
        rw [Set.indicator_of_notMem
          (fun hk ↦ Set.disjoint_left.mp (hC_disj n hkne) hk hk₀), zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    have hR_sum : (fun ω ↦ H ω * Pr (stablePathEval d α (τn n ω) ω)) =
        fun ω ↦ ∑ k : Fin (2 ^ n), (Cset n k).indicator H ω *
          Pr (stablePathEval d α (((k : ℝ) + 1) * δ n) ω) := by
      ext ω
      obtain ⟨k₀, hk₀, htk₀⟩ := hmem_k0 n ω
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀, htk₀]
      · intro k _ hkne
        rw [Set.indicator_of_notMem
          (fun hk ↦ Set.disjoint_left.mp (hC_disj n hkne) hk hk₀), zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [hL_sum, hR_sum, integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      let bk : ℝ := ((k : ℝ) + 1) * δ n
      have hbk_pos : 0 < bk := by positivity
      have hHk_m : Measurable[stableFiltrationPlus d α bk] ((Cset n k).indicator H) := by
        have heq : (Cset n k).indicator H =
            (Cset n k).indicator ({ω | τ ω < ENNReal.ofReal bk}.indicator H) := by
          ext ω
          by_cases hω : ω ∈ Cset n k
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω.2]
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        rw [heq]
        exact ((hH bk hbk_pos).indicator (hC_meas n k)).mono
          (stableFiltration_le_plus d α bk) le_rfl
      have hHk_b : ∀ ω, ‖(Cset n k).indicator H ω‖ ≤ max CH 0 := fun ω ↦ by
        by_cases hω : ω ∈ Cset n k
        · rw [Set.indicator_of_mem hω]; exact (hHb ω).trans (le_max_left CH 0)
        · simp [hω]
      exact stablePathMeasure_markovPlus_mul hα0 hα2 hbk_pos.le hr hHk_m hHk_b
        hg.measurable hgb x
    · intro k _
      have hm := (hH_meas.indicator (stableFiltration_le d α _ _ (hC_meas n k))).mul
        (hPr_cont.measurable.comp (measurable_stablePathEval d α (((k : ℝ) + 1) * δ n)))
      refine (integrable_const (max CH 0 * max Cg 0)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul]
      have h1 : ‖(Cset n k).indicator H ω‖ ≤ max CH 0 := by
        by_cases hω : ω ∈ Cset n k
        · rw [Set.indicator_of_mem hω]; exact (hHb ω).trans (le_max_left CH 0)
        · simp [hω]
      exact mul_le_mul h1 (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hr hgb _)
        (norm_nonneg _) (le_max_right CH 0)
    · intro k _
      have hm := (hH_meas.indicator (stableFiltration_le d α _ _ (hC_meas n k))).mul
        (hg.measurable.comp (measurable_stablePathEval d α ((((k : ℝ) + 1) * δ n) + r)))
      refine (integrable_const (max CH 0 * max Cg 0)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_mul]
      have h1 : ‖(Cset n k).indicator H ω‖ ≤ max CH 0 := by
        by_cases hω : ω ∈ Cset n k
        · rw [Set.indicator_of_mem hω]; exact (hHb ω).trans (le_max_left CH 0)
        · simp [hω]
      exact mul_le_mul h1 ((hgb _).trans (le_max_left Cg 0)) (norm_nonneg _) (le_max_right CH 0)
  have hτn_meas : ∀ n, Measurable (τn n) := fun n ↦
    ((measurable_from_top.comp
      (Nat.measurable_floor.comp ((hτ.measurable.ennreal_toReal).div_const (δ n)))).add
      measurable_const).mul_const (δ n)
  have hτn_ge : ∀ n ω, (τ ω).toReal ≤ τn n ω := fun n ω ↦
    (div_le_iff₀ (hδ_pos n)).mp (Nat.lt_floor_add_one ((τ ω).toReal / δ n)).le
  have hτn_le : ∀ n ω, τn n ω ≤ (τ ω).toReal + δ n := fun n ω ↦ by
    dsimp only [τn]
    have hfl := Nat.floor_le (a := (τ ω).toReal / δ n) (by positivity)
    linarith [(le_div_iff₀ (hδ_pos n)).mp hfl]
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hτn_within : ∀ ω, Tendsto (fun n ↦ τn n ω) atTop (𝓝[Ici (τ ω).toReal] (τ ω).toReal) :=
    fun ω ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hδ_lim) (fun n ↦ hτn_ge n ω) (fun n ↦ hτn_le n ω))
      (Eventually.of_forall fun n ↦ hτn_ge n ω)
  have hLHS_lim : Tendsto (fun n ↦ ∫ ω, H ω * g (stablePathEval d α (τn n ω + r) ω) ∂μ)
      atTop (𝓝 (∫ ω, H ω * g (stablePathEval d α ((τ ω).toReal + r) ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max CH 0 * max Cg 0)
      (fun n ↦ (hH_meas.mul (hg.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
        (((hτn_meas n).add measurable_const).prodMk measurable_id)))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hHb ω).trans (le_max_left CH 0)) ((hgb _).trans (le_max_left Cg 0))
          (norm_nonneg _) (le_max_right CH 0))
      (ae_of_all _ fun ω ↦ ?_)
    have hsh_within : Tendsto (fun n ↦ τn n ω + r) atTop
        (𝓝[Ici ((τ ω).toReal + r)] ((τ ω).toReal + r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_nhds_of_tendsto_nhdsWithin (hτn_within ω)).add tendsto_const_nhds)
        (Eventually.of_forall fun n ↦ add_le_add (hτn_ge n ω) le_rfl)
    have hX := (continuousWithinAt_stablePathEval d α ω
      (add_nonneg ENNReal.toReal_nonneg hr.le)).tendsto.comp hsh_within
    exact tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hX)
  have hRHS_lim : Tendsto (fun n ↦ ∫ ω, H ω * Pr (stablePathEval d α (τn n ω) ω) ∂μ)
      atTop (𝓝 (∫ ω, H ω * Pr (stablePathEval d α (τ ω).toReal ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max CH 0 * max Cg 0)
      (fun n ↦ (hH_meas.mul (hPr_cont.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
        ((hτn_meas n).prodMk measurable_id)))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hHb ω).trans (le_max_left CH 0))
          (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hr hgb _)
          (norm_nonneg _) (le_max_right CH 0))
      (ae_of_all _ fun ω ↦ ?_)
    have hX := (continuousWithinAt_stablePathEval d α ω ENNReal.toReal_nonneg).tendsto.comp
      (hτn_within ω)
    exact tendsto_const_nhds.mul (hPr_cont.continuousAt.tendsto.comp hX)
  exact tendsto_nhds_unique (by simpa only [hstep] using hLHS_lim) hRHS_lim

end StrongMarkov

section QuasiLeftContinuity

private lemma integrableOn_exp_neg_mul_const {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(lam * r)) * C) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-lam * r) * C) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0).mul_const C
  exact h1.congr_fun (fun r _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) = lam⁻¹ := by
  have h1 := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 hlam
  rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h1
  exact h1

private lemma integral_Ioi_shift_exp {t lam : ℝ} {f : ℝ → ℝ} :
    (∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * f (t + r)) =
      Real.exp (lam * t) * ∫ u in Ioi t, Real.exp (-(lam * u)) * f u := by
  have h1 : ∀ r : ℝ, Real.exp (-(lam * r)) * f (t + r) =
      Real.exp (lam * t) * (Real.exp (-(lam * (t + r))) * f (t + r)) := fun r ↦ by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hshift := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ (Ioi t).indicator (fun u ↦ Real.exp (-(lam * u)) * f u) u) t
  rw [← hshift]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have htr : t + r ∈ Ioi t := lt_add_of_pos_right t hr
    rw [Set.indicator_of_mem hr, Set.indicator_of_mem htr]
  · have htr : t + r ∉ Ioi t := fun h ↦ hr (show 0 < r by linarith [Set.mem_Ioi.mp h])
    rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem htr]

private lemma stablePathMeasure_resolvent_strongMarkov {d : ℕ} {α M lam CH Cg : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hM : 0 < M) (hlam : 0 < lam)
    {τ : StablePathSpace d → ℝ≥0∞} (hτ : IsStableStoppingTime d α τ)
    (hτ_le : ∀ ω, τ ω ≤ ENNReal.ofReal M)
    {H : StablePathSpace d → ℝ}
    (hH : ∀ s : ℝ, 0 < s → Measurable[stableFiltration d α s]
      ({ω | τ ω < ENNReal.ofReal s}.indicator H))
    (hHb : ∀ ω, ‖H ω‖ ≤ CH)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hgb : ∀ y, ‖g y‖ ≤ Cg)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, H ω * (∫ r in Ioi (0 : ℝ),
        Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω))
        ∂(stablePathMeasure d α x) =
      ∫ ω, H ω * (∫ r in Ioi (0 : ℝ),
        Real.exp (-(lam * r)) *
          (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y))
        ∂(stablePathMeasure d α x) := by
  let μ := stablePathMeasure d α x
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hH_meas : Measurable H := by
    have hlt : ∀ ω, τ ω < ENNReal.ofReal (M + 1) := fun ω ↦
      lt_of_le_of_lt (hτ_le ω) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one M))
    have heq : H = {ω | τ ω < ENNReal.ofReal (M + 1)}.indicator H := by
      ext ω; rw [Set.indicator_of_mem (hlt ω)]
    rw [heq]
    exact (hH (M + 1) (by positivity)).mono (stableFiltration_le d α (M + 1)) le_rfl
  have hexp_int : Integrable (fun r : ℝ ↦ Real.exp (-(lam * r))) ν := by
    have h1 := integrableOn_exp_neg_mul_const hlam 1
    exact h1.congr_fun (fun r _ ↦ by dsimp only; rw [mul_one]) measurableSet_Ioi
  let FL : StablePathSpace d → ℝ → ℝ := fun ω r ↦
    H ω * (Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω))
  let FR : StablePathSpace d → ℝ → ℝ := fun ω r ↦
    H ω * (Real.exp (-(lam * r)) *
      (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y))
  have hFL_m : Measurable (Function.uncurry FL) :=
    (hH_meas.comp measurable_fst).mul
      (((Real.continuous_exp.measurable.comp (measurable_snd.const_mul lam).neg)).mul
        (hg.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
          (((hτ.measurable.ennreal_toReal.comp measurable_fst).add measurable_snd).prodMk
            measurable_fst))))
  have hFR_m : Measurable (Function.uncurry FR) := by
    have hker : Measurable (fun p : (StablePathSpace d × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        isotropicStableKernel d α p.1.2 (stablePathEval d α (τ p.1.1).toReal p.1.1) p.2 *
          g p.2) :=
      ((measurable_isotropicStableKernel hα0 hα2).comp
        ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_uncurry_stablePathEval d α).comp
            ((hτ.measurable.ennreal_toReal.comp (measurable_fst.comp measurable_fst)).prodMk
              (measurable_fst.comp measurable_fst))).prodMk measurable_snd))).mul
        (hg.measurable.comp measurable_snd)
    exact (hH_meas.comp measurable_fst).mul
      (((Real.continuous_exp.measurable.comp (measurable_snd.const_mul lam).neg)).mul
        hker.stronglyMeasurable.integral_prod_right'.measurable)
  have hFL_int : Integrable (Function.uncurry FL) (μ.prod ν) := by
    refine ((integrable_const (max CH 0 * max Cg 0)).mul_prod hexp_int).mono'
      hFL_m.aestronglyMeasurable (ae_of_all _ fun ⟨ω, r⟩ ↦ ?_)
    dsimp only [Function.uncurry, FL]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 := mul_le_mul ((hHb ω).trans (le_max_left CH 0))
      ((hgb (stablePathEval d α ((τ ω).toReal + r) ω)).trans (le_max_left Cg 0))
      (norm_nonneg _) (le_max_right CH 0)
    have h2 : ‖H ω‖ * (Real.exp (-(lam * r)) * ‖g (stablePathEval d α ((τ ω).toReal + r) ω)‖) =
        (‖H ω‖ * ‖g (stablePathEval d α ((τ ω).toReal + r) ω)‖) * Real.exp (-(lam * r)) := by
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hFR_int : Integrable (Function.uncurry FR) (μ.prod ν) := by
    refine ((integrable_const (max CH 0 * max Cg 0)).mul_prod hexp_int).mono'
      hFR_m.aestronglyMeasurable ?_
    have hr_pos : ∀ᵐ q ∂(μ.prod ν), 0 < q.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hr_pos] with ⟨ω, r⟩ hr
    dsimp only [Function.uncurry, FR]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 := mul_le_mul ((hHb ω).trans (le_max_left CH 0))
      (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hr hgb
        (stablePathEval d α (τ ω).toReal ω))
      (norm_nonneg _) (le_max_right CH 0)
    have h2 : ‖H ω‖ * (Real.exp (-(lam * r)) *
          ‖∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y‖) =
        (‖H ω‖ * ‖∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y‖) *
          Real.exp (-(lam * r)) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hLHS_eq : ∫ ω, H ω * (∫ r in Ioi (0 : ℝ),
        Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω)) ∂μ =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
        (∫ ω, H ω * g (stablePathEval d α ((τ ω).toReal + r) ω) ∂μ) := by
    have hpull : ∀ ω, H ω * (∫ r in Ioi (0 : ℝ),
          Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω)) =
        ∫ r, FL ω r ∂ν := fun ω ↦ by
      rw [← integral_const_mul]
    simp_rw [hpull]
    rw [integral_integral_swap hFL_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hsw : (fun ω ↦ FL ω r) = fun ω ↦
        Real.exp (-(lam * r)) * (H ω * g (stablePathEval d α ((τ ω).toReal + r) ω)) := by
      ext ω; dsimp only [FL]; ring
    rw [hsw, integral_const_mul]
  have hRHS_eq : ∫ ω, H ω * (∫ r in Ioi (0 : ℝ),
        Real.exp (-(lam * r)) *
          (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y)) ∂μ =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
        (∫ ω, H ω *
          (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y) ∂μ) := by
    have hpull : ∀ ω, H ω * (∫ r in Ioi (0 : ℝ),
          Real.exp (-(lam * r)) *
            (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y)) =
        ∫ r, FR ω r ∂ν := fun ω ↦ by
      rw [← integral_const_mul]
    simp_rw [hpull]
    rw [integral_integral_swap hFR_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hsw : (fun ω ↦ FR ω r) = fun ω ↦ Real.exp (-(lam * r)) *
        (H ω * (∫ y, isotropicStableKernel d α r (stablePathEval d α (τ ω).toReal ω) y * g y)) := by
      ext ω; dsimp only [FR]; ring
    rw [hsw, integral_const_mul]
  rw [hLHS_eq, hRHS_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [stablePathMeasure_strongMarkov_shift_mul hα0 hα2 hM hr hτ hτ_le hH hHb hg hgb x]

private lemma stablePathEval_quasiLeftContinuous_bdd {d : ℕ} {α M : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hM : 0 < M) {σ : ℕ → StablePathSpace d → ℝ≥0∞}
    (hσ : ∀ i, IsStableStoppingTime d α (σ i))
    (hmono : ∀ ω, Monotone (fun i ↦ σ i ω))
    (hσ_le : ∀ i ω, σ i ω ≤ ENNReal.ofReal M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x),
      Tendsto (fun i ↦ stablePathEval d α (σ i ω).toReal ω) atTop
        (𝓝 (stablePathEval d α (⨆ i, σ i ω).toReal ω)) := by
  let μ := stablePathMeasure d α x
  let τ : StablePathSpace d → ℝ≥0∞ := fun ω ↦ ⨆ i, σ i ω
  have hτ : IsStableStoppingTime d α τ := IsStableStoppingTime.iSup hσ
  have hτ_le : ∀ ω, τ ω ≤ ENNReal.ofReal M := fun ω ↦ iSup_le fun i ↦ hσ_le i ω
  have hσ_tend : ∀ ω, Tendsto (fun i ↦ (σ i ω).toReal) atTop (𝓝 (τ ω).toReal) := by
    intro ω
    have htop : τ ω ≠ ⊤ := (lt_of_le_of_lt (hτ_le ω) ENNReal.ofReal_lt_top).ne
    have h1 : Tendsto (fun i ↦ σ i ω) atTop (𝓝 (τ ω)) := tendsto_atTop_iSup (hmono ω)
    exact (ENNReal.continuousAt_toReal htop).tendsto.comp h1
  have hex_lim : ∀ ω, ∃ z : EuclideanSpace ℝ (Fin d),
      Tendsto (fun i ↦ stablePathEval d α (σ i ω).toReal ω) atTop (𝓝 z) := by
    intro ω
    by_cases heq : ∃ i₀, (σ i₀ ω).toReal = (τ ω).toReal
    · obtain ⟨i₀, hi₀⟩ := heq
      refine ⟨stablePathEval d α (τ ω).toReal ω, tendsto_atTop_of_eventually_const (i₀ := i₀) ?_⟩
      intro i hi
      have hle1 : (σ i₀ ω).toReal ≤ (σ i ω).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt (hσ_le i ω) ENNReal.ofReal_lt_top).ne (hmono ω hi)
      have hle2 : (σ i ω).toReal ≤ (τ ω).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt (hτ_le ω) ENNReal.ofReal_lt_top).ne
          (le_iSup (fun j ↦ σ j ω) i)
      have heq_i : (σ i ω).toReal = (τ ω).toReal := le_antisymm hle2 (hi₀ ▸ hle1)
      rw [heq_i]
    · push Not at heq
      have hlt : ∀ i, (σ i ω).toReal < (τ ω).toReal := fun i ↦
        lt_of_le_of_ne
          (ENNReal.toReal_mono (lt_of_le_of_lt (hτ_le ω) ENNReal.ofReal_lt_top).ne
            (le_iSup (fun j ↦ σ j ω) i))
          (heq i)
      have ht_pos : 0 < (τ ω).toReal := lt_of_le_of_lt ENNReal.toReal_nonneg (hlt 0)
      obtain ⟨z, hz⟩ := exists_leftLimit_stablePathEval d α ω ht_pos
      refine ⟨z, hz.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hσ_tend ω) (Eventually.of_forall hlt))⟩
  let L : StablePathSpace d → EuclideanSpace ℝ (Fin d) := fun ω ↦
    limUnder atTop (fun i ↦ stablePathEval d α (σ i ω).toReal ω)
  have hL_lim : ∀ ω, Tendsto (fun i ↦ stablePathEval d α (σ i ω).toReal ω) atTop (𝓝 (L ω)) :=
    fun ω ↦ tendsto_nhds_limUnder (hex_lim ω)
  have hL_meas : Measurable L :=
    measurable_of_tendsto_metrizable
      (fun i ↦ (measurable_uncurry_stablePathEval d α).comp
        (((hσ i).measurable.ennreal_toReal).prodMk measurable_id))
      (tendsto_pi_nhds.mpr hL_lim)
  have hkey : ∀ (h g : EuclideanSpace ℝ (Fin d) → ℝ) (Ch Cg : ℝ),
      Continuous h → (∀ z, ‖h z‖ ≤ Ch) → Continuous g → (∀ z, ‖g z‖ ≤ Cg) →
      ∫ ω, h (L ω) * g (L ω) ∂μ =
        ∫ ω, h (L ω) * g (stablePathEval d α (τ ω).toReal ω) ∂μ := by
    intro h g Ch Cg hh hhb hg hgb
    let res : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun lam z ↦
      ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
        (∫ y, isotropicStableKernel d α r z y * g y)
    have hres_cont : ∀ {lam : ℝ}, 0 < lam → Continuous (res lam) := by
      intro lam hlam
      refine continuous_of_dominated (fun z ↦ ?_) (fun z ↦ ?_)
        (integrableOn_exp_neg_mul_const hlam (max Cg 0)) ?_
      · have hm_p : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            isotropicStableKernel d α q.1 z q.2 * g q.2) :=
          ((measurable_isotropicStableKernel hα0 hα2).comp
            (measurable_fst.prodMk ((measurable_const (a := z)).prodMk measurable_snd))).mul
            (hg.measurable.comp measurable_snd)
        exact ((Real.continuous_exp.measurable.comp (measurable_id.const_mul lam).neg).mul
          hm_p.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hr hgb z) (Real.exp_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact continuous_const.mul
          (continuous_integral_isotropicStableKernel_mul hα0 hα2 hr hg.measurable hgb)
    have hres_bdd : ∀ {lam : ℝ}, 0 < lam → ∀ z, ‖res lam z‖ ≤ max Cg 0 / lam := by
      intro lam hlam z
      calc
        ‖res lam z‖ ≤ ∫ r in Ioi (0 : ℝ),
            ‖Real.exp (-(lam * r)) * (∫ y, isotropicStableKernel d α r z y * g y)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * max Cg 0 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_exp_neg_mul_const hlam (max Cg 0)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hr hgb z) (Real.exp_nonneg _)
        _ = max Cg 0 / lam := by
          rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam, div_eq_inv_mul, mul_comm]
    have hres_eq : ∀ {lam : ℝ}, 0 < lam →
        ∫ ω, h (L ω) * res lam (L ω) ∂μ =
          ∫ ω, h (L ω) * res lam (stablePathEval d α (τ ω).toReal ω) ∂μ := by
      intro lam hlam
      have hfixed_j : ∀ j : ℕ,
          ∫ ω, h (stablePathEval d α (σ j ω).toReal ω) * res lam (L ω) ∂μ =
            ∫ ω, h (stablePathEval d α (σ j ω).toReal ω) *
              res lam (stablePathEval d α (τ ω).toReal ω) ∂μ := by
        intro j
        let Hj : StablePathSpace d → ℝ := fun ω ↦ h (stablePathEval d α (σ j ω).toReal ω)
        have hHj_b : ∀ ω, ‖Hj ω‖ ≤ Ch := fun ω ↦ hhb _
        have hHj_adapt : ∀ (σ' : StablePathSpace d → ℝ≥0∞),
            IsStableStoppingTime d α σ' → (∀ ω, σ j ω ≤ σ' ω) →
            ∀ s : ℝ, 0 < s → Measurable[stableFiltration d α s]
              ({ω | σ' ω < ENNReal.ofReal s}.indicator Hj) := by
          intro σ' hσ' hle s hs
          have heq : {ω | σ' ω < ENNReal.ofReal s}.indicator Hj =
              {ω | σ' ω < ENNReal.ofReal s}.indicator
                (fun ω ↦ h ({ω | σ j ω < ENNReal.ofReal s}.indicator
                  (fun ω ↦ stablePathEval d α (σ j ω).toReal ω) ω)) := by
            ext ω
            by_cases hω : σ' ω < ENNReal.ofReal s
            · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
                Set.indicator_of_mem (lt_of_le_of_lt (hle ω) hω)]
            · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
          rw [heq]
          exact (hh.measurable.comp ((hσ j).measurable_eval_indicator hs)).indicator (hσ' s hs)
        have hHj_meas : Measurable Hj :=
          hh.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
            (((hσ j).measurable.ennreal_toReal).prodMk measurable_id))
        have hid_i : ∀ i : ℕ, j ≤ i →
            ∫ ω, Hj ω * (∫ r in Ioi (0 : ℝ),
              Real.exp (-(lam * r)) * g (stablePathEval d α ((σ i ω).toReal + r) ω)) ∂μ =
              ∫ ω, Hj ω * res lam (stablePathEval d α (σ i ω).toReal ω) ∂μ := fun i hij ↦
          stablePathMeasure_resolvent_strongMarkov hα0 hα2 hM hlam (hσ i) (hσ_le i)
            (hHj_adapt (σ i) (hσ i) (fun ω ↦ hmono ω hij)) hHj_b hg hgb x
        have hid_τ : ∫ ω, Hj ω * (∫ r in Ioi (0 : ℝ),
              Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω)) ∂μ =
            ∫ ω, Hj ω * res lam (stablePathEval d α (τ ω).toReal ω) ∂μ :=
          stablePathMeasure_resolvent_strongMarkov hα0 hα2 hM hlam hτ hτ_le
            (hHj_adapt τ hτ (fun ω ↦ le_iSup (fun k ↦ σ k ω) j)) hHj_b hg hgb x
        have hshift_nat : Tendsto (fun k : ℕ ↦ j + k) atTop atTop := by
          simpa only [add_comm] using tendsto_add_atTop_nat j
        have hLHS_lim : Tendsto (fun i : ℕ ↦
            ∫ ω, Hj ω * (∫ r in Ioi (0 : ℝ),
              Real.exp (-(lam * r)) * g (stablePathEval d α ((σ (j + i) ω).toReal + r) ω)) ∂μ)
            atTop (𝓝 (∫ ω, Hj ω * (∫ r in Ioi (0 : ℝ),
              Real.exp (-(lam * r)) * g (stablePathEval d α ((τ ω).toReal + r) ω)) ∂μ)) := by
          have hexp_int := integrableOn_exp_neg_mul_const hlam (max Cg 0)
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * (max Cg 0 / lam))
            (fun i ↦ ?_)
            (integrable_const _)
            (fun i ↦ ae_of_all _ fun ω ↦ by
              rw [norm_mul]
              refine mul_le_mul ((hHj_b ω).trans (le_max_left Ch 0)) ?_ (norm_nonneg _)
                (le_max_right Ch 0)
              calc
                ‖∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) *
                      g (stablePathEval d α ((σ (j + i) ω).toReal + r) ω)‖
                    ≤ ∫ r in Ioi (0 : ℝ), ‖Real.exp (-(lam * r)) *
                      g (stablePathEval d α ((σ (j + i) ω).toReal + r) ω)‖ :=
                  norm_integral_le_integral_norm _
                _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * max Cg 0 := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hexp_int
                    (ae_of_all _ fun r ↦ ?_)
                  dsimp only
                  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
                  exact mul_le_mul_of_nonneg_left ((hgb _).trans (le_max_left Cg 0))
                    (Real.exp_nonneg _)
                _ = max Cg 0 / lam := by
                  rw [integral_mul_const, integral_exp_neg_mul_Ioi hlam, div_eq_inv_mul, mul_comm])
            (ae_of_all _ fun ω ↦ ?_)
          · have hpair : Measurable (fun q : StablePathSpace d × ℝ ↦
                Real.exp (-(lam * q.2)) *
                  g (stablePathEval d α ((σ (j + i) q.1).toReal + q.2) q.1)) :=
              (Real.continuous_exp.measurable.comp (measurable_snd.const_mul lam).neg).mul
                (hg.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
                  ((((hσ (j + i)).measurable.ennreal_toReal.comp measurable_fst).add
                    measurable_snd).prodMk measurable_fst)))
            exact (hHj_meas.mul
              hpair.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
          · refine tendsto_const_nhds.mul ?_
            have hsh : ∀ k, (∫ r in Ioi (0 : ℝ),
                Real.exp (-(lam * r)) * g (stablePathEval d α ((σ (j + k) ω).toReal + r) ω)) =
              Real.exp (lam * (σ (j + k) ω).toReal) *
                ∫ u in Ioi ((σ (j + k) ω).toReal),
                  Real.exp (-(lam * u)) * g (stablePathEval d α u ω) := fun k ↦
              integral_Ioi_shift_exp (f := fun u ↦ g (stablePathEval d α u ω))
            simp_rw [hsh]
            rw [integral_Ioi_shift_exp (f := fun u ↦ g (stablePathEval d α u ω))]
            have ht_lim : Tendsto (fun k ↦ (σ (j + k) ω).toReal) atTop (𝓝 (τ ω).toReal) :=
              (hσ_tend ω).comp hshift_nat
            refine ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ht_lim)).mul ?_
            have h0 : ∀ k, (∫ u in Ioi ((σ (j + k) ω).toReal),
                  Real.exp (-(lam * u)) * g (stablePathEval d α u ω)) =
                ∫ u in Ioi (0 : ℝ), (Ioi ((σ (j + k) ω).toReal)).indicator
                  (fun u ↦ Real.exp (-(lam * u)) * g (stablePathEval d α u ω)) u := fun k ↦ by
              rw [setIntegral_indicator measurableSet_Ioi,
                Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi ENNReal.toReal_nonneg)]
            have h0τ : (∫ u in Ioi ((τ ω).toReal),
                  Real.exp (-(lam * u)) * g (stablePathEval d α u ω)) =
                ∫ u in Ioi (0 : ℝ), (Ioi ((τ ω).toReal)).indicator
                  (fun u ↦ Real.exp (-(lam * u)) * g (stablePathEval d α u ω)) u := by
              rw [setIntegral_indicator measurableSet_Ioi,
                Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi ENNReal.toReal_nonneg)]
            simp_rw [h0]; rw [h0τ]
            refine tendsto_integral_of_dominated_convergence
              (fun u ↦ Real.exp (-(lam * u)) * max Cg 0)
              (fun k ↦ (((Real.continuous_exp.measurable.comp (measurable_id.const_mul lam).neg).mul
                (hg.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
                  (measurable_id.prodMk measurable_const)))).indicator
                measurableSet_Ioi).aestronglyMeasurable)
              hexp_int
              (fun k ↦ ae_of_all _ fun u ↦ by
                by_cases hu : u ∈ Ioi ((σ (j + k) ω).toReal)
                · rw [Set.indicator_of_mem hu, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
                  exact mul_le_mul_of_nonneg_left ((hgb _).trans (le_max_left Cg 0))
                    (Real.exp_nonneg _)
                · rw [Set.indicator_of_notMem hu, norm_zero]
                  exact mul_nonneg (Real.exp_nonneg _) (le_max_right Cg 0))
              ?_
            have hne_ae : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ (τ ω).toReal :=
              ae_restrict_of_ae (by
                rw [ae_iff]
                have : {u : ℝ | ¬ u ≠ (τ ω).toReal} = {(τ ω).toReal} := by ext; simp
                rw [this]; exact measure_singleton _)
            filter_upwards [hne_ae] with u hu
            rcases lt_or_gt_of_ne hu with hlt | hgt
            · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le)]
              have hev : ∀ᶠ k in atTop, u < (σ (j + k) ω).toReal :=
                ht_lim.eventually (Ioi_mem_nhds hlt)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev] with k hk
              exact (Set.indicator_of_notMem (not_lt.mpr hk.le) _).symm
            · rw [Set.indicator_of_mem hgt]
              refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
              have hle : (σ (j + k) ω).toReal ≤ (τ ω).toReal :=
                ENNReal.toReal_mono (lt_of_le_of_lt (hτ_le ω) ENNReal.ofReal_lt_top).ne
                  (le_iSup (fun n ↦ σ n ω) (j + k))
              exact (Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_le_of_lt hle hgt))
                (fun u ↦ Real.exp (-(lam * u)) * g (stablePathEval d α u ω))).symm
        have hRHS_lim : Tendsto (fun i : ℕ ↦
            ∫ ω, Hj ω * res lam (stablePathEval d α (σ (j + i) ω).toReal ω) ∂μ)
            atTop (𝓝 (∫ ω, Hj ω * res lam (L ω) ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * (max Cg 0 / lam))
            (fun i ↦ (hHj_meas.mul ((hres_cont hlam).measurable.comp
              ((measurable_uncurry_stablePathEval d α).comp
                (((hσ (j + i)).measurable.ennreal_toReal).prodMk
                  measurable_id)))).aestronglyMeasurable)
            (integrable_const _)
            (fun i ↦ ae_of_all _ fun ω ↦ by
              rw [norm_mul]
              exact mul_le_mul ((hHj_b ω).trans (le_max_left Ch 0))
                (hres_bdd hlam _) (norm_nonneg _) (le_max_right Ch 0))
            (ae_of_all _ fun ω ↦ tendsto_const_nhds.mul
              (((hres_cont hlam).continuousAt.tendsto).comp
                ((hL_lim ω).comp hshift_nat)))
        have hmatch : ∀ i : ℕ,
            (∫ ω, Hj ω * (∫ r in Ioi (0 : ℝ),
              Real.exp (-(lam * r)) * g (stablePathEval d α ((σ (j + i) ω).toReal + r) ω)) ∂μ) =
            ∫ ω, Hj ω * res lam (stablePathEval d α (σ (j + i) ω).toReal ω) ∂μ := fun i ↦
          hid_i (j + i) (Nat.le_add_right j i)
        rw [← hid_τ]
        exact tendsto_nhds_unique hRHS_lim (by simpa only [hmatch] using hLHS_lim)
      have hL_j : Tendsto (fun j : ℕ ↦
          ∫ ω, h (stablePathEval d α (σ j ω).toReal ω) * res lam (L ω) ∂μ)
          atTop (𝓝 (∫ ω, h (L ω) * res lam (L ω) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * (max Cg 0 / lam))
          (fun j ↦ ((hh.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
            (((hσ j).measurable.ennreal_toReal).prodMk measurable_id))).mul
            ((hres_cont hlam).measurable.comp hL_meas)).aestronglyMeasurable)
          (integrable_const _)
          (fun j ↦ ae_of_all _ fun ω ↦ by
            rw [norm_mul]
            exact mul_le_mul ((hhb _).trans (le_max_left Ch 0))
              (hres_bdd hlam _) (norm_nonneg _) (le_max_right Ch 0))
          (ae_of_all _ fun ω ↦ ((hh.continuousAt.tendsto).comp (hL_lim ω)).mul tendsto_const_nhds)
      have hR_j : Tendsto (fun j : ℕ ↦
          ∫ ω, h (stablePathEval d α (σ j ω).toReal ω) *
            res lam (stablePathEval d α (τ ω).toReal ω) ∂μ)
          atTop (𝓝 (∫ ω, h (L ω) * res lam (stablePathEval d α (τ ω).toReal ω) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * (max Cg 0 / lam))
          (fun j ↦ ((hh.measurable.comp ((measurable_uncurry_stablePathEval d α).comp
            (((hσ j).measurable.ennreal_toReal).prodMk measurable_id))).mul
            ((hres_cont hlam).measurable.comp ((measurable_uncurry_stablePathEval d α).comp
              ((hτ.measurable.ennreal_toReal).prodMk measurable_id)))).aestronglyMeasurable)
          (integrable_const _)
          (fun j ↦ ae_of_all _ fun ω ↦ by
            rw [norm_mul]
            exact mul_le_mul ((hhb _).trans (le_max_left Ch 0))
              (hres_bdd hlam _) (norm_nonneg _) (le_max_right Ch 0))
          (ae_of_all _ fun ω ↦ ((hh.continuousAt.tendsto).comp (hL_lim ω)).mul tendsto_const_nhds)
      exact tendsto_nhds_unique hL_j (by simpa only [hfixed_j] using hR_j)
    have hlam_res_lim : ∀ z : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * res ((n : ℝ) + 1) z) atTop (𝓝 (g z)) := by
      intro z
      have hsub : ∀ n : ℕ, ((n : ℝ) + 1) * res ((n : ℝ) + 1) z =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
            (∫ y, isotropicStableKernel d α (u / ((n : ℝ) + 1)) z y * g y) := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 := integral_comp_mul_left_Ioi'
          (fun u : ℝ ↦ Real.exp (-u) *
            (∫ y, isotropicStableKernel d α (u / ((n : ℝ) + 1)) z y * g y)) 0 hn
        rw [mul_zero, smul_eq_mul] at h1
        rw [← h1]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [mul_div_cancel_left₀ r hn.ne']
      simp_rw [hsub]
      have hgoal : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * g z = g z := by
        rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
      rw [← hgoal]
      have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * max Cg 0) (Ioi 0) volume :=
        (integrableOn_exp_neg_mul_const one_pos (max Cg 0)).congr_fun
          (fun u _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioi
      refine tendsto_integral_of_dominated_convergence (fun u ↦ Real.exp (-u) * max Cg 0)
        (fun n ↦ ?_)
        hexp1
        (fun n ↦ ?_) ?_
      · have hm_p : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            isotropicStableKernel d α (q.1 / ((n : ℝ) + 1)) z q.2 * g q.2) :=
          ((measurable_isotropicStableKernel hα0 hα2).comp
            ((measurable_fst.div_const ((n : ℝ) + 1)).prodMk
              ((measurable_const (a := z)).prodMk measurable_snd))).mul
            (hg.measurable.comp measurable_snd)
        exact ((Real.continuous_exp.measurable.comp measurable_neg).mul
          hm_p.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u / ((n : ℝ) + 1) := div_pos hu (by positivity)
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (norm_integral_isotropicStableKernel_mul_le hα0 hα2 hu_pos hgb z) (Real.exp_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hdiv : Tendsto (fun n : ℕ ↦ u / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact tendsto_const_nhds.mul (tendsto_integral_isotropicStableKernel_mul_zero hα0 hα2
          hg hgb z (fun n ↦ div_pos hu (by positivity)) hdiv)
    have hL_n : Tendsto (fun n : ℕ ↦
        ∫ ω, h (L ω) * (((n : ℝ) + 1) * res ((n : ℝ) + 1) (L ω)) ∂μ)
        atTop (𝓝 (∫ ω, h (L ω) * g (L ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * max Cg 0)
        (fun n ↦ ((hh.measurable.comp hL_meas).mul
          (((hres_cont (by positivity : (0 : ℝ) < (n : ℝ) + 1)).measurable.comp hL_meas).const_mul
            ((n : ℝ) + 1))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hn.le]
          have hbd : ((n : ℝ) + 1) * ‖res ((n : ℝ) + 1) (L ω)‖ ≤ max Cg 0 := by
            calc ((n : ℝ) + 1) * ‖res ((n : ℝ) + 1) (L ω)‖
                ≤ ((n : ℝ) + 1) * (max Cg 0 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hres_bdd hn _) hn.le
            _ = max Cg 0 := mul_div_cancel₀ _ hn.ne'
          exact mul_le_mul ((hhb _).trans (le_max_left Ch 0)) hbd (by positivity)
            (le_max_right Ch 0))
        (ae_of_all _ fun ω ↦ tendsto_const_nhds.mul (hlam_res_lim (L ω)))
    have hR_n : Tendsto (fun n : ℕ ↦
        ∫ ω, h (L ω) * (((n : ℝ) + 1) *
          res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)) ∂μ)
        atTop (𝓝 (∫ ω, h (L ω) * g (stablePathEval d α (τ ω).toReal ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Ch 0 * max Cg 0)
        (fun n ↦ ((hh.measurable.comp hL_meas).mul
          (((hres_cont (by positivity : (0 : ℝ) < (n : ℝ) + 1)).measurable.comp
            ((measurable_uncurry_stablePathEval d α).comp
              ((hτ.measurable.ennreal_toReal).prodMk measurable_id))).const_mul
            ((n : ℝ) + 1))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hn.le]
          have hbd : ((n : ℝ) + 1) *
              ‖res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)‖ ≤ max Cg 0 := by
            calc ((n : ℝ) + 1) * ‖res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)‖
                ≤ ((n : ℝ) + 1) * (max Cg 0 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hres_bdd hn _) hn.le
            _ = max Cg 0 := mul_div_cancel₀ _ hn.ne'
          exact mul_le_mul ((hhb _).trans (le_max_left Ch 0)) hbd (by positivity)
            (le_max_right Ch 0))
        (ae_of_all _ fun ω ↦ tendsto_const_nhds.mul
          (hlam_res_lim (stablePathEval d α (τ ω).toReal ω)))
    have hmatch_n : ∀ n : ℕ,
        (∫ ω, h (L ω) * (((n : ℝ) + 1) * res ((n : ℝ) + 1) (L ω)) ∂μ) =
          ∫ ω, h (L ω) * (((n : ℝ) + 1) *
            res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)) ∂μ := fun n ↦ by
      have h1 : ∀ ω, h (L ω) * (((n : ℝ) + 1) * res ((n : ℝ) + 1) (L ω)) =
          ((n : ℝ) + 1) * (h (L ω) * res ((n : ℝ) + 1) (L ω)) := fun ω ↦ by ring
      have h2 : ∀ ω, h (L ω) * (((n : ℝ) + 1) *
            res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)) =
          ((n : ℝ) + 1) * (h (L ω) *
            res ((n : ℝ) + 1) (stablePathEval d α (τ ω).toReal ω)) := fun ω ↦ by ring
      simp_rw [h1, h2, integral_const_mul]
      rw [hres_eq (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact tendsto_nhds_unique hL_n (by simpa only [hmatch_n] using hR_n)
  have hcoord : ∀ k : Fin d, ∀ᵐ ω ∂μ, L ω k = stablePathEval d α (τ ω).toReal ω k := by
    intro k
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.arctan (z k)
    have hf_cont : Continuous f := Real.continuous_arctan.comp (PiLp.continuous_apply 2 _ k)
    have hf_b : ∀ z, ‖f z‖ ≤ Real.pi / 2 := fun z ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.arctan_mem_Ioo (z k)).1.le, (Real.arctan_mem_Ioo (z k)).2.le⟩
    have hf2_cont : Continuous (fun z ↦ f z * f z) := hf_cont.mul hf_cont
    have hf2_b : ∀ z, ‖f z * f z‖ ≤ (Real.pi / 2) ^ 2 := fun z ↦ by
      rw [norm_mul, sq]
      exact mul_le_mul (hf_b z) (hf_b z) (norm_nonneg _) (by positivity)
    have hAB := hkey f f (Real.pi / 2) (Real.pi / 2) hf_cont hf_b hf_cont hf_b
    have hAC := hkey (fun _ ↦ 1) (fun z ↦ f z * f z) 1 ((Real.pi / 2) ^ 2)
      continuous_const (fun _ ↦ by simp) hf2_cont hf2_b
    simp only [one_mul] at hAC
    have hXτ_meas : Measurable (fun ω ↦ stablePathEval d α (τ ω).toReal ω) :=
      (measurable_uncurry_stablePathEval d α).comp
        ((hτ.measurable.ennreal_toReal).prodMk measurable_id)
    have hint1 : Integrable (fun ω ↦ f (L ω) * f (L ω)) μ :=
      (integrable_const ((Real.pi / 2) ^ 2)).mono'
        (hf2_cont.measurable.comp hL_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hf2_b _)
    have hint2 : Integrable (fun ω ↦ f (L ω) * f (stablePathEval d α (τ ω).toReal ω)) μ :=
      (integrable_const ((Real.pi / 2) ^ 2)).mono'
        ((hf_cont.measurable.comp hL_meas).mul
          (hf_cont.measurable.comp hXτ_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [norm_mul, sq]
          exact mul_le_mul (hf_b _) (hf_b _) (norm_nonneg _) (by positivity))
    have hint3 : Integrable (fun ω ↦ f (stablePathEval d α (τ ω).toReal ω) *
        f (stablePathEval d α (τ ω).toReal ω)) μ :=
      (integrable_const ((Real.pi / 2) ^ 2)).mono'
        (hf2_cont.measurable.comp hXτ_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hf2_b _)
    have hsq_eq : (fun ω ↦ (f (L ω) - f (stablePathEval d α (τ ω).toReal ω)) ^ 2) =
        fun ω ↦ (f (L ω) * f (L ω) -
          2 * (f (L ω) * f (stablePathEval d α (τ ω).toReal ω))) +
          f (stablePathEval d α (τ ω).toReal ω) * f (stablePathEval d α (τ ω).toReal ω) := by
      ext ω; ring
    have hsub_int : Integrable (fun ω ↦ f (L ω) * f (L ω) -
        2 * (f (L ω) * f (stablePathEval d α (τ ω).toReal ω))) μ :=
      hint1.sub (hint2.const_mul 2)
    have hint_sq : Integrable (fun ω ↦
        (f (L ω) - f (stablePathEval d α (τ ω).toReal ω)) ^ 2) μ := by
      rw [hsq_eq]
      exact hsub_int.add hint3
    have hzero : ∫ ω, (f (L ω) - f (stablePathEval d α (τ ω).toReal ω)) ^ 2 ∂μ = 0 := by
      rw [hsq_eq, integral_add hsub_int hint3, integral_sub hint1 (hint2.const_mul 2),
        integral_const_mul, ← hAC, hAB]
      ring
    have hae_sq := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ sq_nonneg _) hint_sq).mp hzero
    filter_upwards [hae_sq] with ω hω
    have hsub : f (L ω) - f (stablePathEval d α (τ ω).toReal ω) = 0 :=
      sq_eq_zero_iff.mp hω
    exact Real.arctan_injective (sub_eq_zero.mp hsub)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  have hEq : L ω = stablePathEval d α (τ ω).toReal ω := by
    ext k; exact hω k
  simpa only [hEq] using hL_lim ω

/-- Blumenthal–Getoor quasi-left-continuity of the canonical isotropic $\alpha$-stable path process
along every increasing sequence of stopping times. -/
theorem stablePathEval_quasiLeftContinuous {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {σ : ℕ → StablePathSpace d → ℝ≥0∞}
    (hσ : ∀ i, IsStableStoppingTime d α (σ i))
    (hmono : ∀ ω, Monotone (fun i ↦ σ i ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), (⨆ i, σ i ω) < ⊤ →
      Tendsto (fun i ↦ stablePathEval d α (σ i ω).toReal ω) atTop
        (𝓝 (stablePathEval d α (⨆ i, σ i ω).toReal ω)) := by
  have htrunc : ∀ M : ℕ, ∀ᵐ ω ∂(stablePathMeasure d α x),
      Tendsto (fun i ↦ stablePathEval d α (min (σ i ω) (ENNReal.ofReal ((M : ℝ) + 1))).toReal ω)
        atTop (𝓝 (stablePathEval d α
          (⨆ i, min (σ i ω) (ENNReal.ofReal ((M : ℝ) + 1))).toReal ω)) := fun M ↦
    stablePathEval_quasiLeftContinuous_bdd hα0 hα2 (by positivity : (0 : ℝ) < (M : ℝ) + 1)
      (fun i ↦ (hσ i).min_const ((M : ℝ) + 1))
      (fun ω a b hab ↦ min_le_min_right _ (hmono ω hab))
      (fun _ _ ↦ min_le_right _ _) x
  filter_upwards [ae_all_iff.mpr htrunc] with ω hω hlt
  obtain ⟨M, hM⟩ := exists_nat_gt (⨆ i, σ i ω).toReal
  have hsup_le : (⨆ i, σ i ω) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmin_i : ∀ i, min (σ i ω) (ENNReal.ofReal ((M : ℝ) + 1)) = σ i ω := fun i ↦
    min_eq_left (le_trans (le_iSup (fun j ↦ σ j ω) i) hsup_le)
  have hmin_sup : (⨆ i, min (σ i ω) (ENNReal.ofReal ((M : ℝ) + 1))) = ⨆ i, σ i ω := by
    simp only [hmin_i]
  simpa only [hmin_i, hmin_sup] using hω M

end QuasiLeftContinuity

end

end ProbabilityTheory
