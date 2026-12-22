module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Measure-Metric $(\varepsilon, \delta)$-Covering Numbers and $(\varepsilon, \delta)$-Entropy

Measure-metric $(\varepsilon, \delta)$-covering numbers `mmCoveringNumber` and
$(\varepsilon, \delta)$-entropy `mmEntropy` of a measure `P` on a pseudo-metric measurable space
`X`, measuring the minimal cardinality of a finite closed $\varepsilon$-ball cover whose complement
has $P$-measure at most $\delta$ (following Shannon's $\varepsilon$-entropy of continuous sources
and Kolmogorov–Tikhomirov metric entropy).

## Main declarations

- `InformationTheory.mmCoveringNumber`, `InformationTheory.mmCoveringNumber_def`,
  `InformationTheory.mmCoveringNumber_le_card`, `InformationTheory.mmCoveringNumber_eq_zero_iff`,
  `InformationTheory.mmCoveringNumber_pos_iff`, `InformationTheory.mmCoveringNumber_zero_measure`,
  `InformationTheory.mmCoveringNumber_of_isEmpty`,
  `InformationTheory.one_le_mmCoveringNumber_of_lt`,
  `InformationTheory.exists_finset_eq_mmCoveringNumber`,
  `InformationTheory.exists_finset_card_eq_mmCoveringNumber`.
- `InformationTheory.mmCoveringNumber_anti_left`,
  `InformationTheory.mmCoveringNumber_anti_right`, `InformationTheory.mmCoveringNumber_anti`,
  `InformationTheory.mmCoveringNumber_mono_measure`,
  `InformationTheory.mmCoveringNumber_le_card_of_subset`,
  `InformationTheory.mmCoveringNumber_le_externalCoveringNumber`,
  `InformationTheory.mmCoveringNumber_le_coveringNumber`,
  `InformationTheory.mmCoveringNumber_lt_top_of_totallyBounded`,
  `InformationTheory.mmCoveringNumber_lt_top_of_separable`,
  `InformationTheory.mmCoveringNumber_ne_top_of_separable`,
  `InformationTheory.mmCoveringNumber_map_le_of_isometry`,
  `InformationTheory.mmCoveringNumber_map_of_isometry_surjective`,
  `InformationTheory.mmCoveringNumber_map_isometry`.
- `InformationTheory.mmEntropy`, `InformationTheory.mmEntropy_def`,
  `InformationTheory.mmEntropy_nonneg`, `InformationTheory.mmEntropy_nonneg_of_lt`,
  `InformationTheory.mmEntropy_eq_zero_of_le`, `InformationTheory.mmEntropy_eq_zero_of_eq_one`,
  `InformationTheory.mmEntropy_eq_zero_of_le_one`, `InformationTheory.mmEntropy_zero_measure`,
  `InformationTheory.one_le_toNat_mmCoveringNumber`, `InformationTheory.exp_mmEntropy_eq`,
  `InformationTheory.mmEntropy_le_log_of_finset`, `InformationTheory.mmEntropy_anti_left`,
  `InformationTheory.mmEntropy_anti_right`,
  `InformationTheory.mmEntropy_anti_left_of_separable`,
  `InformationTheory.mmEntropy_anti_right_of_separable`,
  `InformationTheory.mmEntropy_mono_measure`, `InformationTheory.mmEntropy_map_isometry`.
- `InformationTheory.measure_sub_le_card_mul`,
  `InformationTheory.le_mmCoveringNumber_toENNReal_mul`,
  `InformationTheory.div_le_toNat_mmCoveringNumber`, `InformationTheory.log_div_le_mmEntropy`,
  `InformationTheory.div_le_toNat_mmCoveringNumber_of_separable`,
  `InformationTheory.log_div_le_mmEntropy_of_separable`.
- `InformationTheory.mmCoveringNumber_dirac_of_le`,
  `InformationTheory.mmCoveringNumber_dirac_of_lt`, `InformationTheory.mmCoveringNumber_dirac`,
  `InformationTheory.mmEntropy_dirac`, `InformationTheory.mmCoveringNumber_uniformIcc_le`,
  `InformationTheory.mmCoveringNumber_uniformIcc_ne_top`,
  `InformationTheory.le_mmCoveringNumber_uniformIcc`,
  `InformationTheory.log_div_le_mmEntropy_uniformIcc`,
  `InformationTheory.mmEntropy_uniformIcc_le`,
  `InformationTheory.tendsto_mmEntropy_uniformIcc_nhdsGT_zero`,
  `InformationTheory.four_le_mmCoveringNumber_uniformIcc`,
  `InformationTheory.pos_mmEntropy_uniformIcc`.

## References

* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace InformationTheory

section CoveringNumber

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The measure-metric $(\varepsilon, \delta)$-covering number of a measure `P` on `X`: the minimal
cardinality (in `ℕ∞`) of a finite set `s : Finset X` whose closed $\varepsilon$-balls cover `X`
outside a complement of $P$-measure at most `ENNReal.ofReal δ`. Including `s = ∅` ensures
`mmCoveringNumber P ε δ = 0` precisely when `P Set.univ ≤ ENNReal.ofReal δ`. -/
def mmCoveringNumber (P : Measure X) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ),
    (s.card : ℕ∞)

/-- Definitional unfolding of `InformationTheory.mmCoveringNumber`. -/
theorem mmCoveringNumber_def (P : Measure X) (ε δ : ℝ) :
    mmCoveringNumber P ε δ =
      ⨅ (s : Finset X)
        (_ : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ),
        (s.card : ℕ∞) := by rfl

/-- Any finite witness `s` covering `X` by closed $\varepsilon$-balls up to tail mass
`ENNReal.ofReal δ` bounds `mmCoveringNumber P ε δ` above by `s.card`. -/
theorem mmCoveringNumber_le_card {P : Measure X} {ε δ : ℝ} {s : Finset X}
    (hs : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ) :
    mmCoveringNumber P ε δ ≤ s.card := by
  rw [mmCoveringNumber_def]
  exact iInf₂_le s hs

/-- `mmCoveringNumber P ε δ = 0` if and only if `P Set.univ ≤ ENNReal.ofReal δ`. -/
@[simp]
theorem mmCoveringNumber_eq_zero_iff (P : Measure X) (ε δ : ℝ) :
    mmCoveringNumber P ε δ = 0 ↔ P Set.univ ≤ ENNReal.ofReal δ := by
  rw [mmCoveringNumber_def]
  constructor
  · intro h
    rw [ENat.iInf_eq_zero] at h
    obtain ⟨s, hs⟩ := h
    rw [ENat.iInf_eq_zero] at hs
    obtain ⟨hcov, hcard⟩ := hs
    have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard)
    subst hs_empty
    simpa using hcov
  · intro h
    refine le_antisymm ?_ zero_le
    refine (iInf₂_le (∅ : Finset X) (by simpa using h)).trans ?_
    simp

/-- `mmCoveringNumber P ε δ` is strictly positive if and only if `ENNReal.ofReal δ < P Set.univ`. -/
@[simp]
theorem mmCoveringNumber_pos_iff (P : Measure X) (ε δ : ℝ) :
    0 < mmCoveringNumber P ε δ ↔ ENNReal.ofReal δ < P Set.univ := by
  rw [pos_iff_ne_zero, ne_eq, mmCoveringNumber_eq_zero_iff, not_le]

/-- The measure-metric covering number of the zero measure vanishes. -/
@[simp, grind =]
theorem mmCoveringNumber_zero_measure (ε δ : ℝ) :
    mmCoveringNumber (0 : Measure X) ε δ = 0 := by
  simp [mmCoveringNumber_eq_zero_iff]

/-- On an empty space, `mmCoveringNumber P ε δ = 0`. -/
theorem mmCoveringNumber_of_isEmpty [IsEmpty X] (P : Measure X) (ε δ : ℝ) :
    mmCoveringNumber P ε δ = 0 := by
  simp [mmCoveringNumber_eq_zero_iff, Set.univ_eq_empty_iff.mpr ‹IsEmpty X›]

/-- Whenever `ENNReal.ofReal δ < P Set.univ`, at least one ball is required:
`1 ≤ mmCoveringNumber P ε δ`. -/
theorem one_le_mmCoveringNumber_of_lt {P : Measure X} {ε δ : ℝ}
    (h : ENNReal.ofReal δ < P Set.univ) : 1 ≤ mmCoveringNumber P ε δ :=
  Order.one_le_iff_pos.mpr ((mmCoveringNumber_pos_iff P ε δ).mpr h)

/-- When `mmCoveringNumber P ε δ ≠ ⊤`, there exists a finite witness `s` attaining it in `ℕ∞`. -/
theorem exists_finset_eq_mmCoveringNumber {P : Measure X} {ε δ : ℝ}
    (hfin : mmCoveringNumber P ε δ ≠ ⊤) :
    ∃ s : Finset X, (s.card : ℕ∞) = mmCoveringNumber P ε δ ∧
      P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ := by
  have hex : ∃ s : Finset X,
      P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ := by
    by_contra! hnone
    apply hfin
    rw [mmCoveringNumber_def]
    simp only [iInf_eq_top]
    intro s hcov
    exact absurd hcov (hnone s).not_ge
  let S := { s : Finset X //
    P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ }
  have : Nonempty S := ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨s, hs⟩ := ENat.exists_eq_iInf (fun s : S ↦ (s.val.card : ℕ∞))
  refine ⟨s.val, ?_, s.property⟩
  rw [hs, mmCoveringNumber_def, iInf_subtype']

/-- When `mmCoveringNumber P ε δ ≠ ⊤`, there exists a finite witness `s` with
`s.card = (mmCoveringNumber P ε δ).toNat`. -/
theorem exists_finset_card_eq_mmCoveringNumber {P : Measure X} {ε δ : ℝ}
    (hfin : mmCoveringNumber P ε δ ≠ ⊤) :
    ∃ s : Finset X, s.card = (mmCoveringNumber P ε δ).toNat ∧
      P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ := by
  obtain ⟨s, hcard, hcov⟩ := exists_finset_eq_mmCoveringNumber hfin
  refine ⟨s, ?_, hcov⟩
  simpa using congrArg ENat.toNat hcard

/-- Monotonicity (antitone) of `mmCoveringNumber` in the radius `ε`. -/
theorem mmCoveringNumber_anti_left (P : Measure X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (δ : ℝ) :
    mmCoveringNumber P ε₂ δ ≤ mmCoveringNumber P ε₁ δ := by
  rw [mmCoveringNumber_def, mmCoveringNumber_def]
  refine le_iInf₂ fun s hs ↦ iInf₂_le s ?_
  refine (measure_mono ?_).trans hs
  refine Set.sdiff_subset_sdiff_right ?_
  exact Set.iUnion₂_mono fun x _ ↦ Metric.closedBall_subset_closedBall hε

/-- Monotonicity (antitone) of `mmCoveringNumber` in the tail mass tolerance `δ`. -/
theorem mmCoveringNumber_anti_right (P : Measure X) (ε : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    mmCoveringNumber P ε δ₂ ≤ mmCoveringNumber P ε δ₁ := by
  rw [mmCoveringNumber_def, mmCoveringNumber_def]
  exact le_iInf₂ fun s hs ↦ iInf₂_le s (hs.trans (ENNReal.ofReal_le_ofReal hδ))

/-- Joint antitone monotonicity of `mmCoveringNumber` in `(ε, δ)`. -/
theorem mmCoveringNumber_anti (P : Measure X) {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hδ : δ₁ ≤ δ₂) : mmCoveringNumber P ε₂ δ₂ ≤ mmCoveringNumber P ε₁ δ₁ :=
  (mmCoveringNumber_anti_left P hε δ₂).trans (mmCoveringNumber_anti_right P ε₁ hδ)

/-- Monotonicity of `mmCoveringNumber` in the measure `P`. -/
theorem mmCoveringNumber_mono_measure {P₁ P₂ : Measure X} (hP : P₁ ≤ P₂) (ε δ : ℝ) :
    mmCoveringNumber P₁ ε δ ≤ mmCoveringNumber P₂ ε δ := by
  rw [mmCoveringNumber_def, mmCoveringNumber_def]
  exact le_iInf₂ fun s hs ↦ iInf₂_le s ((hP _).trans hs)

/-- Any finite cover `s` of a set `A` with `P Aᶜ ≤ ENNReal.ofReal δ` bounds
`mmCoveringNumber P ε δ` above by `s.card`. -/
theorem mmCoveringNumber_le_card_of_subset {P : Measure X} {A : Set X} {s : Finset X} {ε δ : ℝ}
    (hcov : A ⊆ ⋃ x ∈ s, Metric.closedBall x ε) (hP : P Aᶜ ≤ ENNReal.ofReal δ) :
    mmCoveringNumber P ε δ ≤ s.card := by
  refine mmCoveringNumber_le_card ?_
  refine (measure_mono ?_).trans hP
  rw [Set.compl_eq_univ_sdiff]
  exact Set.sdiff_subset_sdiff_right hcov

/-- Comparison with Mathlib's `Metric.externalCoveringNumber`: if `P Aᶜ ≤ ENNReal.ofReal δ`, then
`mmCoveringNumber P ε δ ≤ Metric.externalCoveringNumber ε A`. -/
theorem mmCoveringNumber_le_externalCoveringNumber {P : Measure X} {A : Set X} {ε : ℝ≥0}
    {δ : ℝ} (hP : P Aᶜ ≤ ENNReal.ofReal δ) :
    mmCoveringNumber P ε δ ≤ Metric.externalCoveringNumber ε A := by
  rw [Metric.externalCoveringNumber]
  refine le_iInf₂ fun C hC ↦ ?_
  by_cases hfin : C.Finite
  · let s := hfin.toFinset
    have hs_eq : (s : Set X) = C := hfin.coe_toFinset
    have hcovS : A ⊆ ⋃ x ∈ (s : Set X), Metric.closedBall x (ε : ℝ) :=
      Metric.isCover_iff_subset_iUnion_closedBall.mp (by simpa [hs_eq] using hC)
    have hcov : A ⊆ ⋃ x ∈ s, Metric.closedBall x (ε : ℝ) := by simpa using hcovS
    calc
      mmCoveringNumber P ε δ ≤ s.card := mmCoveringNumber_le_card_of_subset hcov hP
      _ = C.encard := by simp [s, hfin.encard_eq_coe_toFinset_card]
  · simp [Set.Infinite.encard_eq hfin]

/-- Comparison with Mathlib's `Metric.coveringNumber`: if `P Aᶜ ≤ ENNReal.ofReal δ`, then
`mmCoveringNumber P ε δ ≤ Metric.coveringNumber ε A`. -/
theorem mmCoveringNumber_le_coveringNumber {P : Measure X} {A : Set X} {ε : ℝ≥0} {δ : ℝ}
    (hP : P Aᶜ ≤ ENNReal.ofReal δ) : mmCoveringNumber P ε δ ≤ Metric.coveringNumber ε A :=
  (mmCoveringNumber_le_externalCoveringNumber hP).trans
    (Metric.externalCoveringNumber_le_coveringNumber ε A)

/-- If `P` is concentrated up to `ENNReal.ofReal δ` on a totally bounded set `A`, then
`mmCoveringNumber P ε δ < ⊤` for every `0 < ε`. -/
theorem mmCoveringNumber_lt_top_of_totallyBounded {P : Measure X} {A : Set X} {ε δ : ℝ}
    (hε : 0 < ε) (hA : TotallyBounded A) (hP : P Aᶜ ≤ ENNReal.ofReal δ) :
    mmCoveringNumber P ε δ < ⊤ := by
  let εnn : ℝ≥0 := ⟨ε, hε.le⟩
  have hε_ne : εnn ≠ 0 := NNReal.coe_ne_zero.mp hε.ne'
  obtain ⟨N, _, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε_ne hA
  have hle : mmCoveringNumber P (εnn : ℝ) δ ≤ N.encard := by
    refine (mmCoveringNumber_le_externalCoveringNumber hP).trans ?_
    exact hN_cov.externalCoveringNumber_le_encard
  exact hle.trans_lt (Set.encard_lt_top_iff.mpr hN_fin)

/-- On a separable space with `OpensMeasurableSpace` and a finite measure `P`, the $(\varepsilon,
\delta)$-covering number is finite whenever `0 < ε` and `0 < δ`. -/
theorem mmCoveringNumber_lt_top_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    mmCoveringNumber P ε δ < ⊤ := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [mmCoveringNumber_of_isEmpty P ε δ]
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq X
  let A : ℕ → Set X := fun n ↦
    Set.univ \ ⋃ k ∈ Finset.range (n + 1), Metric.closedBall (f k) ε
  have hA_meas : ∀ n, NullMeasurableSet (A n) P := fun n ↦ by
    refine (MeasurableSet.univ.diff ?_).nullMeasurableSet
    exact Finset.measurableSet_biUnion _ fun k _ ↦ Metric.isClosed_closedBall.measurableSet
  have hA_anti : Antitone A := fun m n hmn ↦
    Set.sdiff_subset_sdiff_right <|
      Set.biUnion_subset_biUnion_left fun k hk ↦
        Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1))
  have hA_fin : ∃ n, P (A n) ≠ ⊤ := ⟨0, measure_ne_top P (A 0)⟩
  have hA_inter : ⋂ n, A n = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hx_cl : x ∈ closure (Set.range f) := hf.closure_range ▸ Set.mem_univ x
    obtain ⟨y, hy_range, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
    obtain ⟨n, rfl⟩ := hy_range
    refine ⟨n, fun hx ↦ ?_⟩
    apply hx.2
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n)) ?_
    exact Metric.mem_closedBall.mpr (by simpa [dist_comm] using hy_dist.le)
  have htend : Filter.Tendsto (fun n ↦ P (A n)) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
    rw [hA_inter, measure_empty] at h0
    exact h0
  have hP_anti : Antitone (fun n ↦ P (A n)) := fun m n hmn ↦ measure_mono (hA_anti hmn)
  have hlt : ∃ n, P (A n) < ENNReal.ofReal δ :=
    (ENNReal.tendsto_atTop_zero_iff_lt_of_antitone hP_anti).mp htend
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨n, hn⟩ := hlt
  let s : Finset X := (Finset.range (n + 1)).image f
  have hs_cov : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ := by
    have hEq : (⋃ x ∈ s, Metric.closedBall x ε) =
        ⋃ k ∈ Finset.range (n + 1), Metric.closedBall (f k) ε := by
      ext y; simp [s]
    rw [hEq]
    exact hn.le
  exact (mmCoveringNumber_le_card hs_cov).trans_lt (ENat.natCast_lt_top s.card)

/-- Finite $(\varepsilon, \delta)$-covering number (`≠ ⊤`) on separable finite-measure spaces for
`0 < ε` and `0 < δ`. -/
theorem mmCoveringNumber_ne_top_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    mmCoveringNumber P ε δ ≠ ⊤ :=
  (mmCoveringNumber_lt_top_of_separable P hε hδ).ne

section IsometryInvariance

variable [PseudoMetricSpace Y] [MeasurableSpace Y]

private lemma measurableSet_univ_diff_biUnion_closedBall [OpensMeasurableSpace Y]
    (s : Finset Y) (ε : ℝ) :
    MeasurableSet (Set.univ \ ⋃ y ∈ s, Metric.closedBall y ε) :=
  MeasurableSet.univ.diff <|
    Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isClosed_closedBall.measurableSet

/-- Pushforward along an `AEMeasurable` isometry `e : X → Y` cannot increase
`mmCoveringNumber`. -/
theorem mmCoveringNumber_map_le_of_isometry [OpensMeasurableSpace Y] {P : Measure X}
    {e : X → Y} (he_iso : Isometry e) (he_meas : AEMeasurable e P) (ε δ : ℝ) :
    mmCoveringNumber (P.map e) ε δ ≤ mmCoveringNumber P ε δ := by
  classical
  rw [mmCoveringNumber_def, mmCoveringNumber_def]
  refine le_iInf₂ fun s hs ↦ (iInf₂_le (s.image e) ?_).trans ?_
  · rw [Measure.map_apply_of_aemeasurable he_meas
      (measurableSet_univ_diff_biUnion_closedBall (s.image e) ε)]
    have hpre : e ⁻¹' (Set.univ \ ⋃ y ∈ s.image e, Metric.closedBall y ε) =
        Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε := by
      ext z
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
        Finset.mem_image, Metric.mem_closedBall, exists_prop, not_exists, not_and]
      constructor
      · intro h x hx hzx
        exact h (e x) ⟨x, hx, rfl⟩ (by simpa [he_iso.dist_eq] using hzx)
      · intro h y ⟨x, hx, hxy⟩ hzy
        exact h x hx (by simpa [← hxy, he_iso.dist_eq] using hzy)
    rwa [hpre]
  · exact Nat.cast_le.mpr Finset.card_image_le

/-- Pushforward along a surjective `AEMeasurable` isometry `e : X → Y` preserves
`mmCoveringNumber`. -/
theorem mmCoveringNumber_map_of_isometry_surjective [OpensMeasurableSpace Y] {P : Measure X}
    {e : X → Y} (he_iso : Isometry e) (he_surj : Function.Surjective e)
    (he_meas : AEMeasurable e P) (ε δ : ℝ) :
    mmCoveringNumber (P.map e) ε δ = mmCoveringNumber P ε δ := by
  classical
  refine le_antisymm (mmCoveringNumber_map_le_of_isometry he_iso he_meas ε δ) ?_
  rw [mmCoveringNumber_def, mmCoveringNumber_def]
  refine le_iInf₂ fun s' hs' ↦ ?_
  let g : Y → X := Function.surjInv he_surj
  refine (iInf₂_le (s'.image g) ?_).trans (Nat.cast_le.mpr Finset.card_image_le)
  rw [Measure.map_apply_of_aemeasurable he_meas
    (measurableSet_univ_diff_biUnion_closedBall s' ε)] at hs'
  have hpre : e ⁻¹' (Set.univ \ ⋃ y ∈ s', Metric.closedBall y ε) =
      Set.univ \ ⋃ x ∈ s'.image g, Metric.closedBall x ε := by
    ext z
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
      Finset.mem_image, Metric.mem_closedBall, exists_prop, not_exists, not_and]
    constructor
    · intro h x ⟨y, hy, hgy⟩ hzx
      refine h y hy ?_
      rw [← Function.surjInv_eq he_surj y]
      simpa [g, hgy, he_iso.dist_eq] using hzx
    · intro h y hy hzy
      refine h (g y) ⟨y, hy, rfl⟩ ?_
      rw [← he_iso.dist_eq z (g y), Function.surjInv_eq he_surj y]
      exact hzy
  rwa [← hpre]

/-- Isometry invariance of `mmCoveringNumber`: pushing `P` forward along an isometric equivalence
`e : X ≃ᵢ Y` preserves `mmCoveringNumber`. -/
@[simp, grind =]
theorem mmCoveringNumber_map_isometry [OpensMeasurableSpace X] [BorelSpace Y]
    (P : Measure X) (e : X ≃ᵢ Y) (ε δ : ℝ) :
    mmCoveringNumber (P.map e) ε δ = mmCoveringNumber P ε δ :=
  mmCoveringNumber_map_of_isometry_surjective e.isometry e.surjective
    e.continuous.measurable.aemeasurable ε δ

end IsometryInvariance

end CoveringNumber

section Entropy

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The measure-metric $(\varepsilon, \delta)$-entropy of a measure `P` on `X`, defined as
`Real.log ((mmCoveringNumber P ε δ).toNat : ℝ)`. Because `(0 : ℕ∞).toNat = 0`,
`(⊤ : ℕ∞).toNat = 0`, and `Real.log 0 = 0`, `mmEntropy` is always nonnegative and equals `0`
when `mmCoveringNumber ≤ 1` or `= ⊤`; nontrivial logarithmic bounds assume
`mmCoveringNumber P ε δ ≠ ⊤`. -/
def mmEntropy (P : Measure X) (ε δ : ℝ) : ℝ :=
  Real.log ((mmCoveringNumber P ε δ).toNat : ℝ)

/-- Definitional unfolding of `InformationTheory.mmEntropy`. -/
theorem mmEntropy_def (P : Measure X) (ε δ : ℝ) :
    mmEntropy P ε δ = Real.log ((mmCoveringNumber P ε δ).toNat : ℝ) := by rfl

/-- Measure-metric $(\varepsilon, \delta)$-entropy is always nonnegative. -/
theorem mmEntropy_nonneg (P : Measure X) (ε δ : ℝ) : 0 ≤ mmEntropy P ε δ := by
  rw [mmEntropy_def]
  rcases Nat.eq_zero_or_pos (mmCoveringNumber P ε δ).toNat with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- When `ENNReal.ofReal δ < P Set.univ` and `mmCoveringNumber P ε δ ≠ ⊤`,
`1 ≤ (mmCoveringNumber P ε δ).toNat`. -/
theorem one_le_toNat_mmCoveringNumber {P : Measure X} {ε δ : ℝ}
    (hlt : ENNReal.ofReal δ < P Set.univ) (hfin : mmCoveringNumber P ε δ ≠ ⊤) :
    1 ≤ (mmCoveringNumber P ε δ).toNat := by
  have h1 : (1 : ℕ∞) ≤ mmCoveringNumber P ε δ := one_le_mmCoveringNumber_of_lt hlt
  have : ((1 : ℕ) : ℕ∞) ≤ ((mmCoveringNumber P ε δ).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat hfin]
    simpa using h1
  exact Nat.cast_le.mp this

/-- Nonnegativity of `mmEntropy P ε δ` when `ENNReal.ofReal δ < P Set.univ` and
`mmCoveringNumber P ε δ ≠ ⊤` (special case of `mmEntropy_nonneg`). -/
theorem mmEntropy_nonneg_of_lt {P : Measure X} {ε δ : ℝ}
    (hlt : ENNReal.ofReal δ < P Set.univ) (hfin : mmCoveringNumber P ε δ ≠ ⊤) :
    0 ≤ mmEntropy P ε δ := by
  rw [mmEntropy_def]
  exact Real.log_nonneg (Nat.one_le_cast.mpr (one_le_toNat_mmCoveringNumber hlt hfin))

/-- When `P Set.univ ≤ ENNReal.ofReal δ`, `mmEntropy P ε δ = 0`. -/
theorem mmEntropy_eq_zero_of_le {P : Measure X} {ε δ : ℝ}
    (h : P Set.univ ≤ ENNReal.ofReal δ) : mmEntropy P ε δ = 0 := by
  rw [mmEntropy_def, (mmCoveringNumber_eq_zero_iff P ε δ).mpr h]
  simp

/-- When `mmCoveringNumber P ε δ = 1`, `mmEntropy P ε δ = 0`. -/
theorem mmEntropy_eq_zero_of_eq_one {P : Measure X} {ε δ : ℝ}
    (h : mmCoveringNumber P ε δ = 1) : mmEntropy P ε δ = 0 := by
  simp [mmEntropy_def, h]

/-- When `mmCoveringNumber P ε δ ≤ 1`, `mmEntropy P ε δ = 0`. -/
theorem mmEntropy_eq_zero_of_le_one {P : Measure X} {ε δ : ℝ}
    (h : mmCoveringNumber P ε δ ≤ 1) : mmEntropy P ε δ = 0 := by
  have hlt : mmCoveringNumber P ε δ ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  have hn : (mmCoveringNumber P ε δ).toNat ≤ 1 := by
    have : ((mmCoveringNumber P ε δ).toNat : ℕ∞) ≤ (1 : ℕ) := by
      rw [ENat.natCast_toNat hlt]
      simpa using h
    exact Nat.cast_le.mp this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h0 | h1
  · have hcov : mmCoveringNumber P ε δ = 0 := by
      rw [← ENat.natCast_toNat hlt, h0]; simp
    simp [mmEntropy_def, hcov]
  · have hcov : mmCoveringNumber P ε δ = 1 := by
      rw [← ENat.natCast_toNat hlt, h1]; simp
    exact mmEntropy_eq_zero_of_eq_one hcov

/-- The measure-metric entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem mmEntropy_zero_measure (ε δ : ℝ) : mmEntropy (0 : Measure X) ε δ = 0 := by
  simp [mmEntropy_def]

/-- Exponential recovery of the finite covering number: when `ENNReal.ofReal δ < P Set.univ` and
`mmCoveringNumber P ε δ ≠ ⊤`, `Real.exp (mmEntropy P ε δ) = (mmCoveringNumber P ε δ).toNat`. -/
theorem exp_mmEntropy_eq {P : Measure X} {ε δ : ℝ}
    (hlt : ENNReal.ofReal δ < P Set.univ) (hfin : mmCoveringNumber P ε δ ≠ ⊤) :
    Real.exp (mmEntropy P ε δ) = (mmCoveringNumber P ε δ).toNat := by
  rw [mmEntropy_def]
  exact Real.exp_log (Nat.cast_pos.mpr (one_le_toNat_mmCoveringNumber hlt hfin))

/-- Any finite cover `s` witnessing tail mass at most `ENNReal.ofReal δ` bounds `mmEntropy P ε δ`
above by `Real.log s.card`. -/
theorem mmEntropy_le_log_of_finset {P : Measure X} {ε δ : ℝ} {s : Finset X}
    (hs : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ) :
    mmEntropy P ε δ ≤ Real.log s.card := by
  have hle : mmCoveringNumber P ε δ ≤ s.card := mmCoveringNumber_le_card hs
  have hfin : mmCoveringNumber P ε δ ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rcases eq_or_ne (mmCoveringNumber P ε δ) 0 with h0 | hne0
  · rw [mmEntropy_def, h0]
    simp only [ENat.toNat_zero, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
    · simp [hs0]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hspos)
  · have hpos : 0 < (mmCoveringNumber P ε δ).toNat := by
      rw [← ENat.natCast_toNat hfin] at hne0
      exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [h])
    have hcard : (mmCoveringNumber P ε δ).toNat ≤ s.card := by
      have : ((mmCoveringNumber P ε δ).toNat : ℕ∞) ≤ (s.card : ℕ∞) := by
        rwa [ENat.natCast_toNat hfin]
      exact Nat.cast_le.mp this
    rw [mmEntropy_def]
    exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hcard)

private theorem mmEntropy_mono_of_le_ne_top {P₁ P₂ : Measure X} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hle : mmCoveringNumber P₁ ε₁ δ₁ ≤ mmCoveringNumber P₂ ε₂ δ₂)
    (hfin : mmCoveringNumber P₂ ε₂ δ₂ ≠ ⊤) :
    mmEntropy P₁ ε₁ δ₁ ≤ mmEntropy P₂ ε₂ δ₂ := by
  have hfin₁ : mmCoveringNumber P₁ ε₁ δ₁ ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  rcases eq_or_ne (mmCoveringNumber P₁ ε₁ δ₁) 0 with h0 | hne0
  · rw [mmEntropy_def, h0]
    simpa using mmEntropy_nonneg P₂ ε₂ δ₂
  · have hpos₁ : 0 < (mmCoveringNumber P₁ ε₁ δ₁).toNat := by
      rw [← ENat.natCast_toNat hfin₁] at hne0
      exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [h])
    have htoNat : (mmCoveringNumber P₁ ε₁ δ₁).toNat ≤ (mmCoveringNumber P₂ ε₂ δ₂).toNat := by
      have : ((mmCoveringNumber P₁ ε₁ δ₁).toNat : ℕ∞) ≤ ((mmCoveringNumber P₂ ε₂ δ₂).toNat : ℕ∞) :=
        by rwa [ENat.natCast_toNat hfin₁, ENat.natCast_toNat hfin]
      exact Nat.cast_le.mp this
    rw [mmEntropy_def, mmEntropy_def]
    exact Real.log_le_log (Nat.cast_pos.mpr hpos₁) (Nat.cast_le.mpr htoNat)

/-- Antitone monotonicity of `mmEntropy` in the radius `ε`, assuming `mmCoveringNumber P ε₁ δ ≠ ⊤`.
The finiteness guard rules out the totalized `(⊤ : ℕ∞).toNat = 0` collapse. -/
theorem mmEntropy_anti_left (P : Measure X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (δ : ℝ)
    (hfin : mmCoveringNumber P ε₁ δ ≠ ⊤) :
    mmEntropy P ε₂ δ ≤ mmEntropy P ε₁ δ :=
  mmEntropy_mono_of_le_ne_top (mmCoveringNumber_anti_left P hε δ) hfin

/-- Antitone monotonicity of `mmEntropy` in the tail tolerance `δ`, assuming
`mmCoveringNumber P ε δ₁ ≠ ⊤`. -/
theorem mmEntropy_anti_right (P : Measure X) (ε : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hfin : mmCoveringNumber P ε δ₁ ≠ ⊤) :
    mmEntropy P ε δ₂ ≤ mmEntropy P ε δ₁ :=
  mmEntropy_mono_of_le_ne_top (mmCoveringNumber_anti_right P ε hδ) hfin

/-- Antitone monotonicity of `mmEntropy` in the radius `ε` on separable finite-measure spaces. -/
theorem mmEntropy_anti_left_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    {δ : ℝ} (hδ : 0 < δ) :
    mmEntropy P ε₂ δ ≤ mmEntropy P ε₁ δ :=
  mmEntropy_anti_left P hε δ (mmCoveringNumber_ne_top_of_separable P hε₁ hδ)

/-- Antitone monotonicity of `mmEntropy` in the tolerance `δ` on separable finite-measure spaces. -/
theorem mmEntropy_anti_right_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 < ε) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    mmEntropy P ε δ₂ ≤ mmEntropy P ε δ₁ :=
  mmEntropy_anti_right P ε hδ (mmCoveringNumber_ne_top_of_separable P hε hδ₁)

/-- Monotonicity of `mmEntropy` in the measure `P`, assuming `mmCoveringNumber P₂ ε δ ≠ ⊤`. -/
theorem mmEntropy_mono_measure {P₁ P₂ : Measure X} (hP : P₁ ≤ P₂) (ε δ : ℝ)
    (hfin : mmCoveringNumber P₂ ε δ ≠ ⊤) :
    mmEntropy P₁ ε δ ≤ mmEntropy P₂ ε δ :=
  mmEntropy_mono_of_le_ne_top (mmCoveringNumber_mono_measure hP ε δ) hfin

/-- Isometry invariance of `mmEntropy` under isometric equivalences `e : X ≃ᵢ Y`. -/
@[simp, grind =]
theorem mmEntropy_map_isometry [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [BorelSpace Y] (P : Measure X) (e : X ≃ᵢ Y) (ε δ : ℝ) :
    mmEntropy (P.map e) ε δ = mmEntropy P ε δ := by
  simp [mmEntropy_def, mmCoveringNumber_map_isometry]

end Entropy

section LowerBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Finite-cover mass lower bound: if `s` covers `X` up to tail mass `ENNReal.ofReal δ` and each
ball centered at `x ∈ s` meets `T` in mass at most `m`, then
`P T - ENNReal.ofReal δ ≤ s.card * m`. -/
theorem measure_sub_le_card_mul {P : Measure X} {T : Set X} {ε δ : ℝ} {m : ℝ≥0∞}
    {s : Finset X}
    (hs : P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) ≤ ENNReal.ofReal δ)
    (hm : ∀ x ∈ s, P (T ∩ Metric.closedBall x ε) ≤ m) :
    P T - ENNReal.ofReal δ ≤ (s.card : ℝ≥0∞) * m := by
  refine tsub_le_iff_right.mpr ?_
  have hsub : T ⊆ (⋃ x ∈ s, (T ∩ Metric.closedBall x ε)) ∪
      (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) := by
    intro y hy
    by_cases hcov : y ∈ ⋃ x ∈ s, Metric.closedBall x ε
    · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hcov
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨x, hx, hy, hxy⟩)
    · exact Or.inr ⟨Set.mem_univ y, hcov⟩
  calc
    P T ≤ P ((⋃ x ∈ s, (T ∩ Metric.closedBall x ε)) ∪
        (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε)) := measure_mono hsub
    _ ≤ P (⋃ x ∈ s, (T ∩ Metric.closedBall x ε)) +
        P (Set.univ \ ⋃ x ∈ s, Metric.closedBall x ε) := measure_union_le _ _
    _ ≤ (∑ x ∈ s, P (T ∩ Metric.closedBall x ε)) + ENNReal.ofReal δ :=
        add_le_add (measure_biUnion_finset_le s _) hs
    _ ≤ (∑ _x ∈ s, m) + ENNReal.ofReal δ :=
        add_le_add (Finset.sum_le_sum fun x hx ↦ hm x hx) le_rfl
    _ = (s.card : ℝ≥0∞) * m + ENNReal.ofReal δ := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Extended-nonnegative measure-covering lower bound: if every nonempty intersection
`T ∩ Metric.closedBall x ε` has `P`-measure at most `m`, and either `0 < m` or
`mmCoveringNumber P ε δ ≠ ⊤`, then
`P T - ENNReal.ofReal δ ≤ (mmCoveringNumber P ε δ).toENNReal * m`.
The guard `0 < m ∨ mmCoveringNumber P ε δ ≠ ⊤` rules out `⊤ * 0 = 0` in `ℝ≥0∞`. -/
theorem le_mmCoveringNumber_toENNReal_mul {P : Measure X} {T : Set X} {ε δ : ℝ} {m : ℝ≥0∞}
    (hm : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty → P (T ∩ Metric.closedBall x ε) ≤ m)
    (hguard : 0 < m ∨ mmCoveringNumber P ε δ ≠ ⊤) :
    P T - ENNReal.ofReal δ ≤ (mmCoveringNumber P ε δ).toENNReal * m := by
  by_cases hfin : mmCoveringNumber P ε δ = ⊤
  · have hm_pos : 0 < m := hguard.resolve_right (not_not.mpr hfin)
    rw [hfin, ENat.toENNReal_top, ENNReal.top_mul hm_pos.ne']
    exact le_top
  · obtain ⟨s, hcard, hs⟩ := exists_finset_eq_mmCoveringNumber hfin
    have hm_all : ∀ x ∈ s, P (T ∩ Metric.closedBall x ε) ≤ m := fun x _ ↦ by
      rcases Set.eq_empty_or_nonempty (T ∩ Metric.closedBall x ε) with hemp | hne
      · simp [hemp]
      · exact hm x hne
    have hbound := measure_sub_le_card_mul hs hm_all
    rwa [← hcard, ENat.toENNReal_coe]

/-- Real covering-number lower bound: for a finite measure `P` with `0 ≤ δ`, `0 < m`,
`mmCoveringNumber P ε δ ≠ ⊤`, and `P.real (T ∩ closedBall x ε) ≤ m` on nonempty intersections,
`(P.real T - δ) / m ≤ (mmCoveringNumber P ε δ).toNat`. -/
theorem div_le_toNat_mmCoveringNumber {P : Measure X} [IsFiniteMeasure P] {T : Set X}
    {ε δ m : ℝ} (hδ : 0 ≤ δ) (hm_pos : 0 < m) (hfin : mmCoveringNumber P ε δ ≠ ⊤)
    (hm : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty →
      P.real (T ∩ Metric.closedBall x ε) ≤ m) :
    (P.real T - δ) / m ≤ ((mmCoveringNumber P ε δ).toNat : ℝ) := by
  have hm_enn : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty →
      P (T ∩ Metric.closedBall x ε) ≤ ENNReal.ofReal m := fun x hx ↦ by
    have hle := ENNReal.ofReal_le_ofReal (hm x hx)
    rwa [ofReal_measureReal] at hle
  have hbound := le_mmCoveringNumber_toENNReal_mul hm_enn (Or.inr hfin)
  have hcast :
      (mmCoveringNumber P ε δ).toENNReal = ((mmCoveringNumber P ε δ).toNat : ℝ≥0∞) := by
    conv_lhs => rw [← ENat.natCast_toNat hfin, ENat.toENNReal_coe]
  rw [hcast, ← ofReal_measureReal (μ := P) (s := T),
    ← ENNReal.ofReal_sub _ hδ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hbound
  have hreal : P.real T - δ ≤ ((mmCoveringNumber P ε δ).toNat : ℝ) * m :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hm_pos.le)).mp hbound
  exact (div_le_iff₀ hm_pos).mpr hreal

/-- Logarithmic entropy lower bound: under `0 ≤ δ`, `0 < P.real T - δ`, `0 < m`,
`mmCoveringNumber P ε δ ≠ ⊤`, and `P.real (T ∩ closedBall x ε) ≤ m` on nonempty intersections,
`Real.log ((P.real T - δ) / m) ≤ mmEntropy P ε δ`. -/
theorem log_div_le_mmEntropy {P : Measure X} [IsFiniteMeasure P] {T : Set X} {ε δ m : ℝ}
    (hδ : 0 ≤ δ) (hT : 0 < P.real T - δ) (hm_pos : 0 < m)
    (hfin : mmCoveringNumber P ε δ ≠ ⊤)
    (hm : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty →
      P.real (T ∩ Metric.closedBall x ε) ≤ m) :
    Real.log ((P.real T - δ) / m) ≤ mmEntropy P ε δ := by
  rw [mmEntropy_def]
  exact Real.log_le_log (div_pos hT hm_pos)
    (div_le_toNat_mmCoveringNumber hδ hm_pos hfin hm)

/-- Separable-space corollary of `div_le_toNat_mmCoveringNumber`. -/
theorem div_le_toNat_mmCoveringNumber_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {T : Set X} {ε δ m : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hm_pos : 0 < m)
    (hm : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty →
      P.real (T ∩ Metric.closedBall x ε) ≤ m) :
    (P.real T - δ) / m ≤ ((mmCoveringNumber P ε δ).toNat : ℝ) :=
  div_le_toNat_mmCoveringNumber hδ.le hm_pos
    (mmCoveringNumber_ne_top_of_separable P hε hδ) hm

/-- Separable-space corollary of `log_div_le_mmEntropy`. -/
theorem log_div_le_mmEntropy_of_separable [SeparableSpace X] [OpensMeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {T : Set X} {ε δ m : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hT : 0 < P.real T - δ) (hm_pos : 0 < m)
    (hm : ∀ x : X, (T ∩ Metric.closedBall x ε).Nonempty →
      P.real (T ∩ Metric.closedBall x ε) ≤ m) :
    Real.log ((P.real T - δ) / m) ≤ mmEntropy P ε δ :=
  log_div_le_mmEntropy hδ.le hT hm_pos
    (mmCoveringNumber_ne_top_of_separable P hε hδ) hm

end LowerBounds

section Benchmarks

/-- For a Dirac point mass with `1 ≤ δ`, no balls are needed: `mmCoveringNumber (Measure.dirac
x₀) ε δ = 0`. -/
theorem mmCoveringNumber_dirac_of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (x₀ : X) (ε : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    mmCoveringNumber (Measure.dirac x₀) ε δ = 0 := by
  rw [mmCoveringNumber_eq_zero_iff]
  simpa using ENNReal.ofReal_le_ofReal hδ

/-- For a Dirac point mass on a space with `OpensMeasurableSpace`, when `0 ≤ ε` and `δ < 1`,
`mmCoveringNumber (Measure.dirac x₀) ε δ = 1`. -/
theorem mmCoveringNumber_dirac_of_lt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1) :
    mmCoveringNumber (Measure.dirac x₀) ε δ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (mmCoveringNumber_le_card (s := {x₀}) ?_).trans (by simp)
    have hm : MeasurableSet (Set.univ \ ⋃ x ∈ ({x₀} : Finset X), Metric.closedBall x ε) :=
      MeasurableSet.univ.diff <|
        Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
    rw [Measure.dirac_apply' x₀ hm]
    have hnot : x₀ ∉ Set.univ \ ⋃ x ∈ ({x₀} : Finset X), Metric.closedBall x ε := by
      simp [Metric.mem_closedBall, dist_self, hε]
    rw [Set.indicator_of_notMem hnot]
    exact zero_le
  · refine one_le_mmCoveringNumber_of_lt ?_
    have hlt : ENNReal.ofReal δ < 1 := ENNReal.ofReal_lt_one.mpr hδ
    simpa using hlt

/-- Exact evaluation of `mmCoveringNumber (Measure.dirac x₀) ε δ` for `0 ≤ ε`. -/
theorem mmCoveringNumber_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    mmCoveringNumber (Measure.dirac x₀) ε δ = if 1 ≤ δ then 0 else 1 := by
  split_ifs with hδ
  · exact mmCoveringNumber_dirac_of_le x₀ ε hδ
  · exact mmCoveringNumber_dirac_of_lt x₀ hε (not_le.mp hδ)

/-- Every Dirac point mass has vanishing $(\varepsilon, \delta)$-entropy. -/
@[simp, grind =]
theorem mmEntropy_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) (ε δ : ℝ) :
    mmEntropy (Measure.dirac x₀) ε δ = 0 := by
  rcases le_or_gt 1 δ with hδ | hδ
  · simp [mmEntropy_def, mmCoveringNumber_dirac_of_le x₀ ε hδ]
  · rcases le_or_gt 0 ε with hε | hε
    · simp [mmEntropy_def, mmCoveringNumber_dirac_of_lt x₀ hε hδ]
    · have htop : mmCoveringNumber (Measure.dirac x₀) ε δ = ⊤ := by
        rw [mmCoveringNumber_def, iInf_eq_top]
        intro s
        rw [iInf_eq_top]
        intro hcov
        exfalso
        have hball : (⋃ x ∈ s, Metric.closedBall x ε) = ∅ := by
          ext y
          simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop,
            Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
          intro x _
          exact hε.trans_le dist_nonneg
        rw [hball, Set.sdiff_empty, measure_univ] at hcov
        exact (ENNReal.ofReal_lt_one.mpr hδ).not_ge hcov
      simp [mmEntropy_def, htop]

private lemma isFiniteMeasure_uniformIcc :
    IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma uniformIcc_real_univ :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Explicit upper bound for the uniform probability measure on `[0, 1]`: for all `0 < ε` and
`δ : ℝ` (including `δ = 0`), `mmCoveringNumber (volume.restrict (Set.Icc 0 1)) ε δ ≤ ⌊1 / (2 * ε)⌋₊
+ 1`. -/
theorem mmCoveringNumber_uniformIcc_le {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ ≤
      (⌊1 / (2 * ε)⌋₊ + 1 : ℕ) := by
  let N : ℕ := ⌊1 / (2 * ε)⌋₊ + 1
  let s : Finset ℝ := (Finset.range N).image (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * ε)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ s, Metric.closedBall x ε := by
    intro t ht
    have h2ε : 0 < 2 * ε := by positivity
    let k : ℕ := ⌊t / (2 * ε)⌋₊
    have hk_lt : k < N := by
      have hdiv : t / (2 * ε) ≤ 1 / (2 * ε) := div_le_div_of_nonneg_right ht.2 h2ε.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)
    have hk_mem : (2 * (k : ℝ) + 1) * ε ∈ s :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨(2 * (k : ℝ) + 1) * ε, hk_mem, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hlow : (k : ℝ) * (2 * ε) ≤ t := by
      rw [← le_div_iff₀ h2ε]
      exact Nat.floor_le (div_nonneg ht.1 h2ε.le)
    have hhigh : t < ((k : ℝ) + 1) * (2 * ε) := by
      rw [← div_lt_iff₀ h2ε]
      exact Nat.lt_floor_add_one _
    constructor <;> linarith
  have hP : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Measure.restrict_apply (measurableSet_Icc.compl), Set.compl_inter_self, measure_empty]
    exact zero_le
  exact (mmCoveringNumber_le_card_of_subset hcov hP).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp [N])))

/-- Finiteness of the covering number for the uniform measure on `[0, 1]` for all `0 < ε` and
all `δ : ℝ` (including `δ = 0`). -/
theorem mmCoveringNumber_uniformIcc_ne_top {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (mmCoveringNumber_uniformIcc_le hε δ)

private lemma uniformIcc_real_inter_closedBall_le (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε) ≤
      2 * ε := by
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε) :=
    measurableSet_Icc.inter Metric.isClosed_closedBall.measurableSet
  have hle : (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε) ≤ ENNReal.ofReal (2 * ε) := by
    rw [Measure.restrict_apply hmeas]
    refine (measure_mono (Set.inter_subset_left.trans Set.inter_subset_right)).trans ?_
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]
    ring_nf; exact le_rfl
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- Explicit lower bound for the uniform probability measure on `[0, 1]`: for `0 < ε` and
`0 ≤ δ < 1`, the positive integer `c := ⌈(1 - δ) / (2 * ε)⌉₊` satisfies `0 < c` and
`(c : ℕ∞) ≤ mmCoveringNumber (volume.restrict (Set.Icc 0 1)) ε δ`. -/
theorem le_mmCoveringNumber_uniformIcc {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 < ⌈(1 - δ) / (2 * ε)⌉₊ ∧
      (⌈(1 - δ) / (2 * ε)⌉₊ : ℕ∞) ≤
        mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isFiniteMeasure_uniformIcc
  have hm_pos : 0 < 2 * ε := by positivity
  have hm : ∀ x : ℝ,
      (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε).Nonempty →
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε) ≤ 2 * ε := fun x _ ↦
    uniformIcc_real_inter_closedBall_le x hε.le
  have hfin := mmCoveringNumber_uniformIcc_ne_top hε δ
  have hdiv := div_le_toNat_mmCoveringNumber hδ0 hm_pos hfin hm
  rw [uniformIcc_real_univ] at hdiv
  refine ⟨Nat.ceil_pos.mpr (div_pos (by linarith) hm_pos), ?_⟩
  rw [← ENat.natCast_toNat hfin]
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr hdiv)

/-- Explicit logarithmic lower bound on the $(\varepsilon, \delta)$-entropy of the uniform measure
on `[0, 1]`: `Real.log ((1 - δ) / (2 * ε)) ≤ mmEntropy (volume.restrict (Set.Icc 0 1)) ε δ` for
all `0 < ε` and `0 ≤ δ < 1`. -/
theorem log_div_le_mmEntropy_uniformIcc {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Real.log ((1 - δ) / (2 * ε)) ≤ mmEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isFiniteMeasure_uniformIcc
  have hT : 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc (0 : ℝ) 1) - δ := by
    rw [uniformIcc_real_univ]; linarith
  have hm_pos : 0 < 2 * ε := by positivity
  have hm : ∀ x : ℝ,
      (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε).Nonempty →
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall x ε) ≤ 2 * ε := fun x _ ↦
    uniformIcc_real_inter_closedBall_le x hε.le
  have hbound := log_div_le_mmEntropy hδ0 hT hm_pos (mmCoveringNumber_uniformIcc_ne_top hε δ) hm
  simpa [uniformIcc_real_univ] using hbound

/-- Explicit logarithmic upper bound on the $(\varepsilon, \delta)$-entropy of the uniform measure
on `[0, 1]` for all `0 < ε` and `δ : ℝ`. -/
theorem mmEntropy_uniformIcc_le {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    mmEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ ≤
      Real.log ((⌊1 / (2 * ε)⌋₊ + 1 : ℕ) : ℝ) := by
  have hle := mmCoveringNumber_uniformIcc_le hε δ
  have hfin := mmCoveringNumber_uniformIcc_ne_top hε δ
  rcases eq_or_ne (mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ) 0 with h0 | hne0
  · rw [mmEntropy_def, h0]
    simp only [ENat.toNat_zero, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by norm_cast; exact Nat.succ_pos _)
  · have hpos : 0 < (mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ).toNat := by
      rw [← ENat.natCast_toNat hfin] at hne0
      exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [h])
    have htoNat : (mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ).toNat ≤
        ⌊1 / (2 * ε)⌋₊ + 1 := by
      have : ((mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ).toNat : ℕ∞) ≤
          ((⌊1 / (2 * ε)⌋₊ + 1 : ℕ) : ℕ∞) := by
        rwa [ENat.natCast_toNat hfin]
      exact Nat.cast_le.mp this
    rw [mmEntropy_def]
    exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr htoNat)

/-- Divergence of the $(\varepsilon, \delta)$-entropy of the uniform measure on `[0, 1]` as
`ε → 0+` for every `0 ≤ δ < 1`. -/
theorem tendsto_mmEntropy_uniformIcc_nhdsGT_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Filter.Tendsto (fun ε ↦ mmEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) ε δ)
      (𝓝[>] (0 : ℝ)) Filter.atTop := by
  have hdiv : Filter.Tendsto (fun ε : ℝ ↦ (1 - δ) / (2 * ε)) (𝓝[>] (0 : ℝ)) Filter.atTop := by
    have h2 : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ mul_pos zero_lt_two hε⟩
      have hcont : Continuous (fun ε : ℝ ↦ 2 * ε) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.const_mul_atTop (sub_pos.mpr hδ1)
      (tendsto_inv_nhdsGT_zero.comp h2)
  have hlog : Filter.Tendsto (fun ε : ℝ ↦ Real.log ((1 - δ) / (2 * ε)))
      (𝓝[>] (0 : ℝ)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hdiv
  refine Filter.tendsto_atTop_mono' _ ?_ hlog
  exact eventually_nhdsWithin_of_forall fun ε hε ↦
    log_div_le_mmEntropy_uniformIcc hε hδ0 hδ1

/-- At `ε = 1 / 8` and `δ = 0`, at least `4` balls are needed to cover `[0, 1]`. -/
theorem four_le_mmCoveringNumber_uniformIcc :
    (4 : ℕ∞) ≤ mmCoveringNumber (volume.restrict (Set.Icc (0 : ℝ) 1)) (1 / 8) 0 := by
  have h := (le_mmCoveringNumber_uniformIcc (ε := 1 / 8) (δ := 0) (by norm_num) le_rfl
    (by norm_num)).2
  rw [show (1 - (0 : ℝ)) / (2 * (1 / 8)) = (4 : ℕ) by norm_num, Nat.ceil_natCast] at h
  exact h

/-- At `ε = 1 / 8` and `δ = 0`, `mmEntropy` of the uniform measure on `[0, 1]` is strictly
positive (`Real.log 4 ≤ mmEntropy ...`). -/
theorem pos_mmEntropy_uniformIcc :
    0 < mmEntropy (volume.restrict (Set.Icc (0 : ℝ) 1)) (1 / 8) 0 := by
  have h := log_div_le_mmEntropy_uniformIcc (ε := 1 / 8) (δ := 0) (by norm_num) le_rfl
    (by norm_num)
  have hpos : (0 : ℝ) < Real.log ((1 - (0 : ℝ)) / (2 * (1 / 8))) := by
    rw [show (1 - (0 : ℝ)) / (2 * (1 / 8)) = 4 by norm_num]
    exact Real.log_pos (by norm_num)
  exact hpos.trans_le h

end Benchmarks

end InformationTheory
