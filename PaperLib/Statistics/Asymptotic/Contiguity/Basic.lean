module

public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.MeasureTheory.Measure.Real

/-!
# Contiguity of Measure Sequences: Definitions, Characterizations, and Tightness Transfer

Asymptotic contiguity and mutual contiguity (`MeasureTheory.IsContiguous`,
`MeasureTheory.IsMutuallyContiguous`) of indexed families of measures along filters, their preorder
and filter-stability properties, real-mass and uniform-domination criteria, transfer of convergence
in probability and in measure, the quantitative sequential `ε`-`δ` characterization along `atTop`,
and Prokhorov tightness transfer on Hausdorff and Polish Borel spaces.

## Main declarations

- `MeasureTheory.IsContiguous`, `MeasureTheory.isContiguous_def`,
  `MeasureTheory.isContiguous_iff`, `MeasureTheory.isContiguous_iff_tendsto_measureReal`,
  `MeasureTheory.IsContiguous.tendsto_measureReal`: contiguity of indexed measure families along
  a filter `l` and its real-mass characterization for finite measures.
- `MeasureTheory.IsMutuallyContiguous`, `MeasureTheory.isMutuallyContiguous_def`,
  `MeasureTheory.isMutuallyContiguous_iff`: mutual contiguity of indexed measure families.
- `MeasureTheory.IsContiguous.refl`, `MeasureTheory.IsContiguous.trans`,
  `MeasureTheory.isContiguous_bot`, `MeasureTheory.IsContiguous.mono_filter`,
  `MeasureTheory.IsContiguous.congr`, `MeasureTheory.IsMutuallyContiguous.refl`,
  `MeasureTheory.IsMutuallyContiguous.symm`, `MeasureTheory.IsMutuallyContiguous.trans`:
  preorder, equivalence, filter restriction, and eventual congruence properties.
- `MeasureTheory.isContiguous_of_measureReal_le`,
  `MeasureTheory.isMutuallyContiguous_of_abs_measureReal_sub_le`,
  `MeasureTheory.IsContiguous.tendsto_measureReal_dist_ge`,
  `MeasureTheory.IsContiguous.tendsto_measureReal_dist_ge_outer`,
  `MeasureTheory.IsContiguous.tendsto_measureReal_dist_ge_of_aemeasurable`,
  `MeasureTheory.IsContiguous.tendsto_measureReal_dist_ge_of_superset`,
  `MeasureTheory.IsContiguous.tendstoInMeasure`: linear domination, uniform discrepancy, and
  transfer of convergence in probability and in measure.
- `MeasureTheory.isContiguous_atTop_iff_forall_pos_exists_lt`,
  `MeasureTheory.IsContiguous.comp_strictMono`,
  `MeasureTheory.isTightMeasureSet_range_map_of_isContiguous`,
  `MeasureTheory.isTightMeasureSet_range_map_of_isContiguous_polish`: sequential `ε`-`δ`
  characterization, subsequence stability, and tightness transfer.

## References

* Washieu Anan, Gwyneth Liu, *Community Recovery on Noisy Stochastic Block Models*,
  arXiv:2505.08251 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory


section Defs
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- An indexed measure family `Q` is **contiguous** with respect to `P` along `l` if every
measurable event family `A` with `P i (A i) → 0` along `l` satisfies `Q i (A i) → 0` along `l`. -/
def IsContiguous (l : Filter ι) (Q P : (i : ι) → Measure (Ω i)) : Prop :=
  ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
    Tendsto (fun i ↦ P i (A i)) l (𝓝 0) → Tendsto (fun i ↦ Q i (A i)) l (𝓝 0)

/-- Unfolding lemma for `IsContiguous`. -/
theorem isContiguous_def (l : Filter ι) (Q P : (i : ι) → Measure (Ω i)) :
    IsContiguous l Q P = ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i ↦ P i (A i)) l (𝓝 0) → Tendsto (fun i ↦ Q i (A i)) l (𝓝 0) := (rfl)

/-- Characterization of `IsContiguous`. -/
@[simp, grind =]
theorem isContiguous_iff {l : Filter ι} {Q P : (i : ι) → Measure (Ω i)} :
    IsContiguous l Q P ↔ ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i ↦ P i (A i)) l (𝓝 0) → Tendsto (fun i ↦ Q i (A i)) l (𝓝 0) := Iff.rfl

/-- Two indexed measure families `P` and `Q` are **mutually contiguous** along `l` if both
`IsContiguous l Q P` and `IsContiguous l P Q` hold. -/
def IsMutuallyContiguous (l : Filter ι) (P Q : (i : ι) → Measure (Ω i)) : Prop :=
  IsContiguous l Q P ∧ IsContiguous l P Q

/-- Unfolding lemma for `IsMutuallyContiguous`. -/
theorem isMutuallyContiguous_def (l : Filter ι) (P Q : (i : ι) → Measure (Ω i)) :
    IsMutuallyContiguous l P Q = (IsContiguous l Q P ∧ IsContiguous l P Q) := (rfl)

/-- Characterization of `IsMutuallyContiguous`. -/
@[simp, grind =]
theorem isMutuallyContiguous_iff {l : Filter ι} {P Q : (i : ι) → Measure (Ω i)} :
    IsMutuallyContiguous l P Q ↔ IsContiguous l Q P ∧ IsContiguous l P Q := Iff.rfl

private lemma tendsto_measure_zero_iff_measureReal {l : Filter ι}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {A : (i : ι) → Set (Ω i)} :
    Tendsto (fun i ↦ μ i (A i)) l (𝓝 0) ↔ Tendsto (fun i ↦ (μ i).real (A i)) l (𝓝 0) := by
  refine ⟨fun h ↦ by simpa [Function.comp_def, measureReal_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h, fun h ↦ ?_⟩
  have h' := ENNReal.tendsto_ofReal h; simp only [ENNReal.ofReal_zero] at h'
  exact h'.congr fun i ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μ i) _)]

/-- Real-mass characterization of contiguity for families of finite measures. -/
theorem isContiguous_iff_tendsto_measureReal {l : Filter ι} {Q P : (i : ι) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] :
    IsContiguous l Q P ↔ ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0) → Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) := by
  simp only [isContiguous_iff, tendsto_measure_zero_iff_measureReal]

/-- Applying contiguity to real-valued masses of measurable events for finite measures. -/
theorem IsContiguous.tendsto_measureReal {l : Filter ι} {Q P : (i : ι) → Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] (hQP : IsContiguous l Q P)
    {A : (i : ι) → Set (Ω i)} (hA : ∀ i, MeasurableSet (A i))
    (hP : Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 0)) :
    Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) :=
  isContiguous_iff_tendsto_measureReal.mp hQP A hA hP
end Defs


section Characterizations
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Contiguity is reflexive along any filter. -/
@[refl]
theorem IsContiguous.refl (l : Filter ι) (P : (i : ι) → Measure (Ω i)) : IsContiguous l P P :=
  fun _ _ h ↦ h

/-- Contiguity is transitive along any filter. -/
theorem IsContiguous.trans {l : Filter ι} {R Q P : (i : ι) → Measure (Ω i)}
    (hRQ : IsContiguous l R Q) (hQP : IsContiguous l Q P) : IsContiguous l R P :=
  fun A hA hP ↦ hRQ A hA (hQP A hA hP)

/-- Every measure family is vacuously contiguous along the bottom filter `⊥`. -/
theorem isContiguous_bot (Q P : (i : ι) → Measure (Ω i)) : IsContiguous (⊥ : Filter ι) Q P :=
  fun _ _ _ ↦ tendsto_bot

/-- Contiguity is preserved when restricting a filter `l` to any principal subset `s : Set ι`. -/
theorem IsContiguous.mono_filter {l : Filter ι} {Q P : (i : ι) → Measure (Ω i)}
    (hQP : IsContiguous l Q P) (s : Set ι) : IsContiguous (l ⊓ 𝓟 s) Q P := by
  intro A hA hPA
  classical
  let A' : (i : ι) → Set (Ω i) := fun i ↦ if i ∈ s then A i else ∅
  have hA'_meas (i : ι) : MeasurableSet (A' i) := by
    dsimp only [A']; split_ifs <;> [exact hA i; exact MeasurableSet.empty]
  have hPA' : Tendsto (fun i ↦ P i (A' i)) l (𝓝 0) := by
    rw [tendsto_def]; intro U hU
    obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := mem_inf_iff.mp (tendsto_def.mp hPA U hU)
    filter_upwards [ht₁] with i hi
    change P i (if i ∈ s then A i else ∅) ∈ U
    by_cases his : i ∈ s
    · rw [ite_eq_left his]; exact show i ∈ (fun j ↦ P j (A j)) ⁻¹' U from hsub ▸ ⟨hi, ht₂ his⟩
    · rw [ite_eq_right his, measure_empty]; exact mem_of_mem_nhds hU
  refine ((hQP A' hA'_meas hPA').mono_left inf_le_left).congr' ?_
  filter_upwards [inf_le_right (b := 𝓟 s) (mem_principal_self s)] with i hi using by simp [A', hi]

/-- Mutual contiguity is reflexive along any filter. -/
@[refl]
theorem IsMutuallyContiguous.refl (l : Filter ι) (P : (i : ι) → Measure (Ω i)) :
    IsMutuallyContiguous l P P := ⟨.refl l P, .refl l P⟩

/-- Mutual contiguity is symmetric along any filter. -/
@[symm]
theorem IsMutuallyContiguous.symm {l : Filter ι} {P Q : (i : ι) → Measure (Ω i)}
    (h : IsMutuallyContiguous l P Q) : IsMutuallyContiguous l Q P := ⟨h.2, h.1⟩

/-- Mutual contiguity is transitive along any filter. -/
theorem IsMutuallyContiguous.trans {l : Filter ι} {P Q R : (i : ι) → Measure (Ω i)}
    (hPQ : IsMutuallyContiguous l P Q) (hQR : IsMutuallyContiguous l Q R) :
    IsMutuallyContiguous l P R := ⟨hQR.1.trans hPQ.1, hPQ.2.trans hQR.2⟩

/-- Pointwise eventual congruence of measures preserves contiguity. -/
theorem IsContiguous.congr {l : Filter ι} {Q₁ Q₂ P₁ P₂ : (i : ι) → Measure (Ω i)}
    (hQP : IsContiguous l Q₁ P₁) (hQ : ∀ᶠ i in l, Q₁ i = Q₂ i) (hP : ∀ᶠ i in l, P₁ i = P₂ i) :
    IsContiguous l Q₂ P₂ := fun A hA hPA ↦
  (hQP A hA (hPA.congr' (by filter_upwards [hP] with i hi using by rw [hi]))).congr'
    (by filter_upwards [hQ] with i hi using by rw [hi])

section FiniteMeasures
variable {l : Filter ι} {Q P : (i : ι) → Measure (Ω i)}
  [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]

/-- Linear-domination criterion `(Q i).real A ≤ c * (P i).real A + b i` for contiguity. -/
theorem isContiguous_of_measureReal_le (c : ℝ) {b : ι → ℝ}
    (hb : Tendsto b l (𝓝 0))
    (hle : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A → (Q i).real A ≤ c * (P i).real A + b i) :
    IsContiguous l Q P := by
  rw [isContiguous_iff_tendsto_measureReal]; intro A hA hPA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hPA.const_mul c).add hb) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with i hi using hi (A i) (hA i)

/-- Uniform event-discrepancy criterion `|(Q i).real A - (P i).real A| ≤ b i` (`b i → 0`). -/
theorem isMutuallyContiguous_of_abs_measureReal_sub_le {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (hdiff : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A → |(Q i).real A - (P i).real A| ≤ b i) :
    IsMutuallyContiguous l P Q :=
  ⟨isContiguous_of_measureReal_le 1 hb (by
      filter_upwards [hdiff] with i hi A hA; linarith [(le_abs_self _).trans (hi A hA)]),
    isContiguous_of_measureReal_le 1 hb (by
      filter_upwards [hdiff] with i hi A hA; linarith [(neg_le_abs _).trans (hi A hA)])⟩

/-- Transfer of convergence in probability for measurable deviation events. -/
theorem IsContiguous.tendsto_measureReal_dist_ge {M : Type*} [PseudoMetricSpace M]
    (hQP : IsContiguous l Q P) {X Y : (i : ι) → Ω i → M} {ε : ℝ}
    (hmeas : ∀ i, MeasurableSet {ω | ε ≤ dist (X i ω) (Y i ω)})
    (hP : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0)) :
    Tendsto (fun i ↦ (Q i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0) :=
  hQP.tendsto_measureReal hmeas hP

/-- Transfer of outer convergence in probability via measurable hulls `toMeasurable (P i)`. -/
theorem IsContiguous.tendsto_measureReal_dist_ge_outer {M : Type*} [PseudoMetricSpace M]
    (hQP : IsContiguous l Q P) {X Y : (i : ι) → Ω i → M} {ε : ℝ}
    (hP : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0)) :
    Tendsto (fun i ↦ (Q i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0) := by
  let B : (i : ι) → Set (Ω i) := fun i ↦ toMeasurable (P i) {ω | ε ≤ dist (X i ω) (Y i ω)}
  have hQB := hQP.tendsto_measureReal (A := B) (fun _ ↦ measurableSet_toMeasurable _ _)
    (hP.congr fun i ↦ by simp [B, measureReal_def, measure_toMeasurable])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQB
    (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (subset_toMeasurable (P i) _))

/-- Transfer of convergence in probability for `AEMeasurable` maps on Borel spaces. -/
theorem IsContiguous.tendsto_measureReal_dist_ge_of_aemeasurable
    {M : Type*} [PseudoMetricSpace M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M]
    (hQP : IsContiguous l Q P) {X Y : (i : ι) → Ω i → M} {ε : ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hP : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0)) :
    Tendsto (fun i ↦ (Q i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0) := by
  have hnull (i : ι) : NullMeasurableSet {ω | ε ≤ dist (X i ω) (Y i ω)} (P i) :=
    nullMeasurableSet_le aemeasurable_const (continuous_dist.measurable.comp_aemeasurable
      ((hX i).prodMk (hY i)))
  let B : (i : ι) → Set (Ω i) := fun i ↦ toMeasurable (P i) {ω | ε ≤ dist (X i ω) (Y i ω)}
  have hPB : Tendsto (fun i ↦ (P i).real (B i)) l (𝓝 0) :=
    hP.congr fun i ↦ measureReal_congr (NullMeasurableSet.toMeasurable_ae_eq (hnull i)).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hQP.tendsto_measureReal (fun _ ↦ measurableSet_toMeasurable _ _) hPB)
    (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (subset_toMeasurable (P i) _))

/-- Transfer of convergence in probability via measurable dominating supersets `B i`. -/
theorem IsContiguous.tendsto_measureReal_dist_ge_of_superset {M : Type*} [PseudoMetricSpace M]
    (hQP : IsContiguous l Q P) {X Y : (i : ι) → Ω i → M} {ε : ℝ}
    {B : (i : ι) → Set (Ω i)} (hB_meas : ∀ i, MeasurableSet (B i))
    (hB_sub : ∀ i, {ω | ε ≤ dist (X i ω) (Y i ω)} ⊆ B i)
    (hPB : Tendsto (fun i ↦ (P i).real (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ (Q i).real {ω | ε ≤ dist (X i ω) (Y i ω)}) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hQP.tendsto_measureReal hB_meas hPB) (fun _ ↦ measureReal_nonneg)
    (fun i ↦ measureReal_mono (hB_sub i))

end FiniteMeasures

/-- Transfer of `edist`-based convergence in measure across contiguous measure families. -/
theorem IsContiguous.tendstoInMeasure {E : Type*} [PseudoEMetricSpace E] {l : Filter ι}
    {Q P : (i : ι) → Measure (Ω i)} (hQP : IsContiguous l Q P) {X Y : (i : ι) → Ω i → E}
    (hP : ∀ ε > (0 : ℝ≥0∞), Tendsto (fun i ↦ P i {ω | ε ≤ edist (X i ω) (Y i ω)}) l (𝓝 0)) :
    ∀ ε > (0 : ℝ≥0∞), Tendsto (fun i ↦ Q i {ω | ε ≤ edist (X i ω) (Y i ω)}) l (𝓝 0) := by
  intro ε hε
  let B : (i : ι) → Set (Ω i) := fun i ↦ toMeasurable (P i) {ω | ε ≤ edist (X i ω) (Y i ω)}
  have hQB := hQP B (fun _ ↦ measurableSet_toMeasurable _ _)
    ((hP ε hε).congr fun _ ↦ (measure_toMeasurable _).symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQB
    (fun _ ↦ zero_le) (fun _ ↦ measure_mono (subset_toMeasurable _ _))

section Sequential
variable {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
  {Q P : (n : ℕ) → Measure (Ωₙ n)} [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)]

/-- Quantitative `ε`-`δ` characterization of sequential contiguity for finite measures. -/
theorem isContiguous_atTop_iff_forall_pos_exists_lt :
    IsContiguous atTop Q P ↔ ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Set (Ωₙ n),
      MeasurableSet A → (P n).real A < δ → (Q n).real A < ε := by
  refine ⟨fun hQP ↦ ?_, fun h A hA hP ↦ ?_⟩
  · by_contra! hbad
    obtain ⟨ε₀, hε₀, hbad⟩ := hbad
    let Good (n k : ℕ) : Prop :=
      ∃ B : Set (Ωₙ n), MeasurableSet B ∧ (P n).real B < (1 / 2 : ℝ) ^ k ∧ ε₀ ≤ (Q n).real B
    choose φ hφ_ge hφ_good using fun k : ℕ ↦ hbad ((1 / 2 : ℝ) ^ k) (by positivity) k
    let ψ : ℕ → ℕ := fun k ↦ Nat.recOn k (φ 0) (fun m prev ↦ φ (max (m + 1) (prev + 1)))
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (Nat.lt_succ_self (ψ k)).trans_le ((le_max_right (k + 1) (ψ k + 1)).trans (hφ_ge _))
    have hψ_good (k : ℕ) : Good (ψ k) k := by
      cases k with
      | zero => exact hφ_good 0
      | succ k =>
        obtain ⟨B, hBm, hBP, hBQ⟩ := hφ_good (max (k + 1) (ψ k + 1))
        exact ⟨B, hBm, hBP.trans_le
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)), hBQ⟩
    let decPred : ∀ n, Decidable (∃ k : ℕ, ψ k = n ∧ Good n k) := fun _ ↦ Classical.propDecidable _
    let A : (n : ℕ) → Set (Ωₙ n) := fun n ↦ @dite (Set (Ωₙ n)) (∃ k : ℕ, ψ k = n ∧ Good n k)
      (decPred n) (fun h ↦ h.choose_spec.2.choose) (fun _ ↦ ∅)
    have hA_pos (n : ℕ) (h : ∃ k : ℕ, ψ k = n ∧ Good n k) : A n = h.choose_spec.2.choose := by
      dsimp only [A]; cases decPred n with | isFalse hn => exact absurd h hn | isTrue _ => rfl
    have hA_neg (n : ℕ) (h : ¬ ∃ k : ℕ, ψ k = n ∧ Good n k) : A n = ∅ := by
      dsimp only [A]; cases decPred n with | isFalse _ => rfl | isTrue hp => exact absurd hp h
    have hA_meas (n : ℕ) : MeasurableSet (A n) := by
      by_cases h : ∃ k : ℕ, ψ k = n ∧ Good n k
      · rw [hA_pos n h]; exact h.choose_spec.2.choose_spec.1
      · rw [hA_neg n h]; exact MeasurableSet.empty
    have hA_P : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨ψ K, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      by_cases h : ∃ k : ℕ, ψ k = n ∧ Good n k
      · rw [hA_pos n h]
        exact h.choose_spec.2.choose_spec.2.1.trans_le ((pow_le_pow_of_le_one (by positivity)
          (by norm_num) (hψ_strict.le_iff_le.mp (h.choose_spec.1.symm ▸ hn))).trans hK.le)
      · rw [hA_neg n h, measureReal_empty]; exact hε
    have hA_Q_sub : Tendsto (fun k ↦ (Q (ψ k)).real (A (ψ k))) atTop (𝓝 0) :=
      (hQP.tendsto_measureReal hA_meas hA_P).comp hψ_strict.tendsto_atTop
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hA_Q_sub ε₀ hε₀
    have hQK := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hQK
    have hex_K : ∃ k : ℕ, ψ k = ψ K ∧ Good (ψ K) k := ⟨K, rfl, hψ_good K⟩
    linarith [show ε₀ ≤ (Q (ψ K)).real (A (ψ K)) by
      rw [hA_pos (ψ K) hex_K]; exact hex_K.choose_spec.2.choose_spec.2.2]
  · rw [tendsto_measure_zero_iff_measureReal, Metric.tendsto_atTop] at hP ⊢
    intro ε hε
    obtain ⟨δ, hδ, N₁, hN₁⟩ := h ε hε
    obtain ⟨N₂, hN₂⟩ := hP δ hδ
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hPn := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hPn ⊢
    exact hN₁ n (le_of_max_le_left hn) (A n) (hA n) hPn

/-- Sequential contiguity along `atTop` is preserved under any strictly monotone subsequence. -/
theorem IsContiguous.comp_strictMono (hQP : IsContiguous atTop Q P) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsContiguous atTop (fun k ↦ Q (φ k)) (fun k ↦ P (φ k)) := by
  rw [isContiguous_atTop_iff_forall_pos_exists_lt] at hQP ⊢
  intro ε hε; obtain ⟨δ, hδ, N, hN⟩ := hQP ε hε
  exact ⟨δ, hδ, N, fun k hk A hA hPA ↦ hN (φ k) (hk.trans (hφ.id_le k)) A hA hPA⟩

/-- Tightness transfer across contiguous finite measures on Hausdorff Borel spaces when the range
of `(P n).map (X n)` is tight and each singleton `{(Q n).map (X n)}` is tight. -/
theorem isTightMeasureSet_range_map_of_isContiguous
    {𝓧 : Type*} [TopologicalSpace 𝓧] [T2Space 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    {X : (n : ℕ) → Ωₙ n → 𝓧} (hX_P : ∀ n, AEMeasurable (X n) (P n))
    (hX_Q : ∀ n, AEMeasurable (X n) (Q n)) (hQP : IsContiguous atTop Q P)
    (hP_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)))
    (hQ_single : ∀ n, IsTightMeasureSet {(Q n).map (X n)}) :
    IsTightMeasureSet (Set.range fun n ↦ (Q n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hP_tight ⊢
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ by simp [hε_top]⟩
  have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨δ, hδ, N, hN⟩ :=
    isContiguous_atTop_iff_forall_pos_exists_lt.mp hQP (ε.toReal / 2) (half_pos hε_real)
  obtain ⟨K_inf, hK_inf_comp, hK_inf_le⟩ :=
    hP_tight (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ))
  have hK_fin (n : Fin N) : ∃ K : Set 𝓧, IsCompact K ∧ ((Q n).map (X n)) Kᶜ ≤ ε := by
    obtain ⟨K, hKc, hKle⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hQ_single n)) ε hε
    exact ⟨K, hKc, hKle _ rfl⟩
  choose K_n hK_n_comp hK_n_le using hK_fin
  let K : Set 𝓧 := K_inf ∪ ⋃ i : Fin N, K_n i
  have hK_comp : IsCompact K := hK_inf_comp.union (isCompact_iUnion hK_n_comp)
  refine ⟨K, hK_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (measure_mono (compl_subset_compl.mpr
      ((subset_iUnion K_n ⟨n, hn⟩).trans subset_union_right))).trans (hK_n_le ⟨n, hn⟩)
  · have hKc_meas : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
    let A : Set (Ωₙ n) := toMeasurable (P n) (X n ⁻¹' Kᶜ)
    have hP_Kc : (P n) (X n ⁻¹' Kᶜ) ≤ ENNReal.ofReal (δ / 2) := by
      rw [← Measure.map_apply_of_aemeasurable (hX_P n) hKc_meas]
      exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hK_inf_le _ ⟨n, rfl⟩)
    have hPA_lt : (P n).real A < δ := by
      rw [measureReal_def, measure_toMeasurable]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_Kc
      rw [ENNReal.toReal_ofReal (half_pos hδ).le] at hle; linarith
    have hQA_lt := hN n (not_lt.mp hn) A (measurableSet_toMeasurable _ _) hPA_lt
    have hQ_pre : (Q n).real (X n ⁻¹' Kᶜ) ≤ ε.toReal := by
      linarith [measureReal_mono (μ := Q n) (subset_toMeasurable (P n) (X n ⁻¹' Kᶜ))]
    rw [Measure.map_apply_of_aemeasurable (hX_Q n) hKc_meas,
      ← ENNReal.ofReal_toReal hε_top, ← ENNReal.ofReal_toReal (measure_ne_top (Q n) _)]
    exact ENNReal.ofReal_le_ofReal hQ_pre

/-- Tightness transfer across contiguous finite measures on Polish Borel spaces. -/
theorem isTightMeasureSet_range_map_of_isContiguous_polish
    {𝓧 : Type*} [TopologicalSpace 𝓧] [PolishSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    {X : (n : ℕ) → Ωₙ n → 𝓧} (hX_P : ∀ n, AEMeasurable (X n) (P n))
    (hX_Q : ∀ n, AEMeasurable (X n) (Q n)) (hQP : IsContiguous atTop Q P)
    (hP_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n))) :
    IsTightMeasureSet (Set.range fun n ↦ (Q n).map (X n)) := by
  let _ := upgradeIsCompletelyMetrizable 𝓧
  refine isTightMeasureSet_range_map_of_isContiguous hX_P hX_Q hQP hP_tight fun n ↦ ?_
  have : IsFiniteMeasure ((Q n).map (X n)) :=
    (Measure.isFiniteMeasure_map_iff (hX_Q n)).mpr inferInstance
  exact isTightMeasureSet_singleton
end Sequential
end Characterizations

end MeasureTheory

end
