module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Renewal.Basic

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Spread-Out Measures and Lebesgue Density Minorization

This module develops spread-out Borel measures on $\mathbb{R}$
(`MeasureTheory.Measure.IsSpreadOut`),
spread-out sequence laws on general measure spaces (`ProbabilityTheory.HasSpreadOutLaw`), concrete
spread-out and singular witnesses (restricted Lebesgue measure on $[0, 1]$, positive-rate
exponential distributions, Dirac point masses, and exponential renewal arrival sequences),
Radon–Nikodym level-set Lebesgue minorization, Besicovitch $\frac{3}{4}$-density subintervals,
Tonelli convolution fiber minorization, and Stone's uniform closed-interval minorization for
even convolution powers of finite spread-out measures.

## Main declarations

- `MeasureTheory.Measure.IsSpreadOut`: predicate asserting that some positive additive convolution
  power $\nu^{*n}$ ($n \ge 1$) of a Borel measure $\nu$ on $\mathbb{R}$ is not mutually singular
  with respect to Lebesgue measure.
- `ProbabilityTheory.HasSpreadOutLaw`: predicate asserting that some positive-index term $H_{n_0}$
  ($n_0 \ge 1$) of a real-valued sequence on a measure space has pushforward law not mutually
  singular with respect to Lebesgue measure.
- `MeasureTheory.Measure.not_mutuallySingular_volume_restrict_Icc_zero_one`,
  `MeasureTheory.Measure.isSpreadOut_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.not_mutuallySingular_expMeasure_volume`,
  `ProbabilityTheory.isSpreadOut_expMeasure`,
  `MeasureTheory.Measure.not_isSpreadOut_dirac_zero`,
  `MeasureTheory.Measure.not_isSpreadOut_zero`,
  `ProbabilityTheory.hasSpreadOutLaw_arrival_of_expMeasure`,
  `ProbabilityTheory.not_hasSpreadOutLaw_zero_dirac`: spread-out witnesses and non-witnesses for
  measures and renewal arrival sequences, together with probability-measure separation witnesses
  `MeasureTheory.Measure.exists_isProbabilityMeasure_isSpreadOut` and
  `MeasureTheory.Measure.exists_isProbabilityMeasure_not_isSpreadOut`.
- `MeasureTheory.Measure.exists_pos_measurableSet_lintegral_le_of_not_mutuallySingular_volume`,
  `MeasureTheory.Measure.IsSpreadOut.exists_convolutionPower_lintegral_minorization`:
  Radon–Nikodym level-set Lebesgue minorization for finite measures and finite spread-out measures.
- `MeasureTheory.exists_Icc_inter_volume_ge_three_fourths`,
  `MeasureTheory.mul_setLIntegral_le_setLIntegral_add_of_fiber_volume_ge`,
  `MeasureTheory.volume_fiber_sub_ge_quarter_of_three_fourths`,
  `MeasureTheory.Measure.IsSpreadOut.exists_Icc_convolutionPower_lintegral_minorization`:
  Besicovitch $\frac{3}{4}$-density intervals, Tonelli convolution fiber minorization, and uniform
  interval Lebesgue minorization for convolution powers of finite spread-out measures.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace MeasureTheory.Measure

/-! ### Spread-out Borel measures on `ℝ` -/

/-- A Borel measure `ν` on `ℝ` is *spread-out* if some positive additive convolution power
`ν.convolutionPower n` (`n ≥ 1`) is not mutually singular with respect to Lebesgue measure
`volume`. -/
def IsSpreadOut (ν : Measure ℝ) : Prop :=
  ∃ n ≥ 1, ¬ Measure.MutuallySingular (ν.convolutionPower n) volume

/-- Equivalence characterization of `MeasureTheory.Measure.IsSpreadOut`. -/
@[simp, grind =]
theorem isSpreadOut_iff {ν : Measure ℝ} :
    ν.IsSpreadOut ↔ ∃ n ≥ 1, ¬ Measure.MutuallySingular (ν.convolutionPower n) volume :=
  Iff.rfl

/-- An s-finite Borel measure on `ℝ` that is not mutually singular with respect to Lebesgue measure
is already spread-out at exponent `n = 1`. -/
theorem isSpreadOut_of_not_mutuallySingular_volume {ν : Measure ℝ} [SFinite ν]
    (hν : ¬ Measure.MutuallySingular ν volume) : ν.IsSpreadOut := by
  refine ⟨1, le_rfl, ?_⟩
  rwa [ν.convolutionPower_one]

private lemma convolutionPower_mono {μ ν : Measure ℝ} [SFinite ν]
    (hle : μ ≤ ν) (n : ℕ) : μ.convolutionPower n ≤ ν.convolutionPower n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [convolutionPower_succ, convolutionPower_succ]
    exact Measure.map_mono (Measure.prod_mono ih hle) measurable_add

/-- Monotonicity of `IsSpreadOut` under domination by an s-finite measure. -/
theorem IsSpreadOut.mono {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ.IsSpreadOut) (hle : μ ≤ ν) : ν.IsSpreadOut := by
  obtain ⟨n, hn, hnsing⟩ := hμ
  exact ⟨n, hn, fun hνsing ↦ hnsing (hνsing.mono (convolutionPower_mono hle n) le_rfl)⟩

/-- Any finite positive scalar multiple of an s-finite spread-out measure is spread-out. -/
theorem IsSpreadOut.smul {ν : Measure ℝ} [SFinite ν] (hν : ν.IsSpreadOut) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞) : (c • ν).IsSpreadOut := by
  obtain ⟨n, hn, hnsing⟩ := hν
  refine ⟨n, hn, fun hsing ↦ hnsing ?_⟩
  rw [convolutionPower_smul] at hsing
  have hcn0 : c ^ n ≠ 0 := pow_ne_zero n hc0
  have hcntop : c ^ n ≠ ∞ := ENNReal.pow_ne_top hctop
  have heq : ν.convolutionPower n = (c ^ n)⁻¹ • (c ^ n • ν.convolutionPower n) := by
    rw [smul_smul, ENNReal.inv_mul_cancel hcn0 hcntop, one_smul]
  rw [heq]
  exact hsing.smul (c ^ n)⁻¹

/-- Adding an s-finite Borel measure preserves the spread-out property. -/
theorem IsSpreadOut.add_right {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : μ.IsSpreadOut) : (μ + ν).IsSpreadOut :=
  hμ.mono (Measure.le_add_right le_rfl)

/-- Adding an s-finite Borel measure on the left preserves the spread-out property. -/
theorem IsSpreadOut.add_left {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hν : ν.IsSpreadOut) : (μ + ν).IsSpreadOut :=
  hν.mono (Measure.le_add_left le_rfl)

/-! ### Spread-out witnesses and non-witnesses on `ℝ` -/

private lemma not_mutuallySingular_volume_of_ac_ne_zero {ν : Measure ℝ}
    (hac : ν ≪ volume) (hne : ν ≠ 0) :
    ¬ Measure.MutuallySingular ν volume :=
  fun hsing ↦ hne (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing)

/-- Lebesgue measure restricted to `[0, 1]` is not mutually singular with respect to `volume`. -/
theorem not_mutuallySingular_volume_restrict_Icc_zero_one :
    ¬ Measure.MutuallySingular (volume.restrict (Set.Icc (0 : ℝ) 1)) volume := by
  refine not_mutuallySingular_volume_of_ac_ne_zero Measure.restrict_le_self.absolutelyContinuous ?_
  intro hzero
  have hmass : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by simp
  rw [hzero] at hmass
  simp at hmass

/-- Lebesgue measure restricted to `[0, 1]` is spread-out (already at `n = 1`). -/
theorem isSpreadOut_volume_restrict_Icc_zero_one :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).IsSpreadOut :=
  isSpreadOut_of_not_mutuallySingular_volume not_mutuallySingular_volume_restrict_Icc_zero_one

/-- No Dirac point mass on `ℝ` is spread-out. -/
theorem not_isSpreadOut_dirac (x : ℝ) : ¬ (Measure.dirac x).IsSpreadOut := by
  rw [isSpreadOut_iff]
  rintro ⟨n, -, hnsing⟩
  rw [convolutionPower_dirac] at hnsing
  exact hnsing (mutuallySingular_dirac _ volume)

/-- The Dirac point mass at `0` on `ℝ` is not spread-out. -/
theorem not_isSpreadOut_dirac_zero : ¬ (Measure.dirac (0 : ℝ)).IsSpreadOut :=
  not_isSpreadOut_dirac 0

/-- The zero measure on `ℝ` is not spread-out. -/
theorem not_isSpreadOut_zero : ¬ (0 : Measure ℝ).IsSpreadOut := by
  rw [isSpreadOut_iff]
  rintro ⟨n, hn, hnsing⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hnsing (by simp)

/-- Non-vacuity witness: there exists a Borel probability measure on `ℝ` that is spread-out. -/
theorem exists_isProbabilityMeasure_isSpreadOut :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.IsSpreadOut := by
  refine ⟨volume.restrict (Set.Icc (0 : ℝ) 1), ⟨?_⟩, isSpreadOut_volume_restrict_Icc_zero_one⟩
  simp

/-- Non-tautology witness: there exists a Borel probability measure on `ℝ` that is not
spread-out. -/
theorem exists_isProbabilityMeasure_not_isSpreadOut :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ¬ ν.IsSpreadOut :=
  ⟨Measure.dirac 0, inferInstance, not_isSpreadOut_dirac_zero⟩

/-! ### Radon–Nikodym level-set minorization -/

/-- **Radon–Nikodym level-set minorization.** If a finite Borel measure `ν` on `ℝ` is not mutually
singular with respect to Lebesgue measure `volume`, then there exist `ε₀ > 0` and a measurable set
`s ⊆ ℝ` of positive Lebesgue measure such that
`ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume ≤ ∫⁻ x, g x ∂ν` for every measurable
`g : ℝ → ℝ≥0∞`. -/
theorem exists_pos_measurableSet_lintegral_le_of_not_mutuallySingular_volume
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ¬ Measure.MutuallySingular ν volume) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ s : Set ℝ, MeasurableSet s ∧ 0 < volume s ∧
      ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume ≤ ∫⁻ x, g x ∂ν := by
  let h := ν.rnDeriv volume
  have hh_meas : Measurable h := Measure.measurable_rnDeriv ν volume
  have hh_not_ae_zero : ¬ (h =ᵐ[volume] 0) :=
    fun hzero ↦ hν ((Measure.rnDeriv_eq_zero ν volume).mp hzero)
  have hpos_set : 0 < volume {x : ℝ | 0 < h x} := by
    rw [pos_iff_ne_zero]
    intro hnull
    apply hh_not_ae_zero
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun _ hx ↦ pos_iff_ne_zero.mpr hx) hnull
  have hcover : {x : ℝ | 0 < h x} ⊆
      ⋃ k : ℕ, {x : ℝ | ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≤ h x} := by
    intro x hx
    simp only [Set.mem_iUnion]
    rcases eq_or_ne (h x) ∞ with htop | hfin
    · exact ⟨0, by simp [htop]⟩
    · have htoReal_pos : 0 < (h x).toReal := ENNReal.toReal_pos hx.ne' hfin
      obtain ⟨k, hk⟩ := exists_nat_gt ((h x).toReal)⁻¹
      refine ⟨k, ?_⟩
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkle : ((k : ℝ) + 1)⁻¹ ≤ (h x).toReal := by
        rw [inv_le_comm₀ hkpos htoReal_pos]
        exact hk.le.trans (by linarith)
      exact (ENNReal.ofReal_le_ofReal hkle).trans_eq (ENNReal.ofReal_toReal hfin)
  have hex_k : ∃ k : ℕ, 0 < volume {x : ℝ | ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≤ h x} := by
    by_contra! hall
    refine hpos_set.ne' (measure_mono_null hcover ?_)
    rw [measure_iUnion_null_iff]
    exact fun k ↦ nonpos_iff_eq_zero.mp (hall k)
  obtain ⟨k, hk⟩ := hex_k
  let ε₀ : ℝ := ((k : ℝ) + 1)⁻¹
  have hε₀ : 0 < ε₀ := by positivity
  let s : Set ℝ := {x : ℝ | ENNReal.ofReal ε₀ ≤ h x}
  have hs_meas : MeasurableSet s := measurableSet_le measurable_const hh_meas
  refine ⟨ε₀, hε₀, s, hs_meas, hk, fun g hg ↦ ?_⟩
  calc
    ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume
      = ∫⁻ x in s, ENNReal.ofReal ε₀ * g x ∂volume := (lintegral_const_mul _ hg).symm
    _ ≤ ∫⁻ x in s, h x * g x ∂volume := by
      refine setLIntegral_mono (hh_meas.mul hg) fun x hx ↦ ?_
      have hx' : ENNReal.ofReal ε₀ ≤ h x := hx
      gcongr
    _ ≤ ∫⁻ x, h x * g x ∂volume := setLIntegral_le_lintegral s _
    _ = ∫⁻ x, g x ∂(volume.withDensity h) :=
      (lintegral_withDensity_eq_lintegral_mul _ hh_meas hg).symm
    _ ≤ ∫⁻ x, g x ∂ν := lintegral_mono' (Measure.withDensity_rnDeriv_le ν volume) le_rfl

/-- **Convolution-power Lebesgue minorization.** Every finite spread-out Borel measure `ν` on `ℝ`
admits an exponent `n ≥ 1`, a density scale `ε₀ > 0`, and a measurable set `s ⊆ ℝ` of positive
Lebesgue measure such that
`ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume ≤ ∫⁻ x, g x ∂(ν.convolutionPower n)` for every
measurable `g : ℝ → ℝ≥0∞`. -/
theorem IsSpreadOut.exists_convolutionPower_lintegral_minorization
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν.IsSpreadOut) :
    ∃ n ≥ 1, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ s : Set ℝ, MeasurableSet s ∧ 0 < volume s ∧
      ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume ≤
          ∫⁻ x, g x ∂(ν.convolutionPower n) := by
  obtain ⟨n, hn, hnsing⟩ := hν
  obtain ⟨ε₀, hε₀, s, hs, hpos, hle⟩ :=
    exists_pos_measurableSet_lintegral_le_of_not_mutuallySingular_volume hnsing
  exact ⟨n, hn, ε₀, hε₀, s, hs, hpos, hle⟩

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Spread-out laws of real-valued sequences -/

/-- A sequence of real-valued functions `H : ℕ → Ω → ℝ` on a measure space `(Ω, μ)` has a
*spread-out law* under `μ` if there exists `n₀ ≥ 1` such that the pushforward measure
`μ.map (H n₀)` is not mutually singular with respect to Lebesgue measure `volume`. -/
def HasSpreadOutLaw {Ω : Type*} [MeasurableSpace Ω] (H : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ n₀ ≥ 1, ¬ Measure.MutuallySingular (μ.map (H n₀)) volume

/-- Equivalence characterization of `ProbabilityTheory.HasSpreadOutLaw`. -/
@[simp, grind =]
theorem hasSpreadOutLaw_iff {Ω : Type*} [MeasurableSpace Ω]
    {H : ℕ → Ω → ℝ} {μ : Measure Ω} :
    HasSpreadOutLaw H μ ↔ ∃ n₀ ≥ 1, ¬ Measure.MutuallySingular (μ.map (H n₀)) volume :=
  Iff.rfl

/-- Almost-everywhere congruence of sequence laws preserves `HasSpreadOutLaw`. -/
theorem HasSpreadOutLaw.congr_ae {Ω : Type*} [MeasurableSpace Ω] {H H' : ℕ → Ω → ℝ}
    {μ : Measure Ω} (hH : HasSpreadOutLaw H μ) (hae : ∀ n, H n =ᵐ[μ] H' n) :
    HasSpreadOutLaw H' μ := by
  obtain ⟨n₀, hn₀, hnsing⟩ := hH
  refine ⟨n₀, hn₀, ?_⟩
  rwa [← Measure.map_congr (hae n₀)]

/-- Every exponential distribution of positive rate `r > 0` is not mutually singular with respect
to Lebesgue measure. -/
theorem not_mutuallySingular_expMeasure_volume {r : ℝ} (hr : 0 < r) :
    ¬ Measure.MutuallySingular (expMeasure r) volume := by
  have hac : expMeasure r ≪ volume := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact Measure.not_mutuallySingular_volume_of_ac_ne_zero hac (NeZero.ne _)

/-- Every exponential distribution of positive rate `r > 0` is spread-out (already at `n = 1`). -/
theorem isSpreadOut_expMeasure {r : ℝ} (hr : 0 < r) :
    (expMeasure r).IsSpreadOut := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact Measure.isSpreadOut_of_not_mutuallySingular_volume
    (not_mutuallySingular_expMeasure_volume hr)

/-- If `(X n)` are independent real random variables with common spread-out law `ν`, then the
partial-sum sequence `k ↦ ∑ i ∈ Finset.range k, X i ω` has a spread-out law. -/
theorem hasSpreadOutLaw_partialSum_of_isSpreadOut {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) ν P) (hν : ν.IsSpreadOut) :
    HasSpreadOutLaw (fun k ω ↦ ∑ i ∈ Finset.range k, X i ω) P := by
  obtain ⟨n₀, hn₀, hnsing⟩ := hν
  refine ⟨n₀, hn₀, ?_⟩
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hlaw (Finset.range n₀)
  have hfn : (fun ω ↦ ∑ i ∈ Finset.range n₀, X i ω) = ∑ i ∈ Finset.range n₀, X i := by
    ext ω
    simp
  change ¬ Measure.MutuallySingular (P.map (fun ω ↦ ∑ i ∈ Finset.range n₀, X i ω)) volume
  rwa [hfn, hsum.map_eq, Finset.card_range]

/-- For independent exponential renewal increments `T : ℕ → Ω → ℝ≥0` of rate `r : ℝ≥0` on a
probability space, the coerced arrival-epoch sequence
`k ↦ (TauCeti.Probability.arrival T k ω : ℝ)` has a spread-out law. -/
theorem hasSpreadOutLaw_arrival_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    HasSpreadOutLaw (fun k ω ↦ (TauCeti.Probability.arrival T k ω : ℝ)) P := by
  have hr : 0 < (r : ℝ) := TauCeti.Probability.pos_of_hasLaw_expMeasure (hlaw 0)
  have hindep' : iIndepFun (fun i ω ↦ (T i ω : ℝ)) P :=
    hindep.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ measurable_coe_nnreal_real
  have hsum := hasSpreadOutLaw_partialSum_of_isSpreadOut hindep' hlaw (isSpreadOut_expMeasure hr)
  refine hsum.congr_ae fun k ↦ Eventually.of_forall fun ω ↦ ?_
  simp [TauCeti.Probability.arrival_def]

/-- The identically zero sequence does not have a spread-out law under `Measure.dirac 0`. -/
theorem not_hasSpreadOutLaw_zero_dirac :
    ¬ HasSpreadOutLaw (fun _ _ ↦ (0 : ℝ)) (Measure.dirac (0 : ℝ)) := by
  rw [hasSpreadOutLaw_iff]
  rintro ⟨n₀, -, hnsing⟩
  rw [Measure.map_const, measure_univ, one_smul] at hnsing
  exact hnsing (mutuallySingular_dirac _ volume)

/-- The identity sequence `n x ↦ x` on `ℝ` has a spread-out law under `expMeasure r` for every
`r > 0`. -/
theorem hasSpreadOutLaw_id_expMeasure {r : ℝ} (hr : 0 < r) :
    HasSpreadOutLaw (fun _ (x : ℝ) ↦ x) (expMeasure r) :=
  ⟨1, le_rfl, by simpa using not_mutuallySingular_expMeasure_volume hr⟩

/-- The identity sequence `n x ↦ x` on `ℝ` does not have a spread-out law under any Dirac mass
`Measure.dirac a`. -/
theorem not_hasSpreadOutLaw_id_dirac (a : ℝ) :
    ¬ HasSpreadOutLaw (fun _ (x : ℝ) ↦ x) (Measure.dirac a) := by
  rw [hasSpreadOutLaw_iff]
  rintro ⟨n₀, -, hnsing⟩
  rw [Measure.map_id'] at hnsing
  exact hnsing (mutuallySingular_dirac a volume)

/-- Non-vacuity witness: there exists a real-valued sequence on a nontrivial probability space
`(ℝ, μ)` with a spread-out law. -/
theorem exists_hasSpreadOutLaw :
    ∃ (H : ℕ → ℝ → ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ ∧ HasSpreadOutLaw H μ :=
  ⟨fun _ x ↦ x, expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one,
    hasSpreadOutLaw_id_expMeasure zero_lt_one⟩

/-- Non-tautology witness: there exists a real-valued sequence on a nontrivial probability space
`(ℝ, μ)` that does not have a spread-out law. -/
theorem exists_not_hasSpreadOutLaw :
    ∃ (H : ℕ → ℝ → ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ ∧ ¬ HasSpreadOutLaw H μ :=
  ⟨fun _ x ↦ x, Measure.dirac (1 : ℝ), inferInstance, not_hasSpreadOutLaw_id_dirac 1⟩

end ProbabilityTheory

namespace MeasureTheory

/-! ### Besicovitch density intervals and Tonelli convolution minorization -/

/-- **Besicovitch $\frac{3}{4}$-density subinterval.** Every measurable set `s ⊆ ℝ` of positive
Lebesgue measure admits `a : ℝ` and `η > 0` such that `s ∩ [a, a + η]` has Lebesgue measure at
least `ENNReal.ofReal (3 / 4 * η)`. -/
theorem exists_Icc_inter_volume_ge_three_fourths {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : 0 < volume s) :
    ∃ a : ℝ, ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal (3 / 4 * η) ≤ volume (s ∩ Set.Icc a (a + η)) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) s
  have hex : ∃ x ∈ s,
      Tendsto (fun r ↦ volume (s ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1) := by
    by_contra! hall
    have hae_false : ∀ᵐ _ ∂volume.restrict s, False := by
      filter_upwards [hae, ae_restrict_mem hs] with x hx hxs
      exact hall x hxs hx
    have hnull : (volume.restrict s) {x : ℝ | ¬ False} = 0 := ae_iff.mp hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hnull
    exact hpos.ne' hnull
  obtain ⟨x, -, hx⟩ := hex
  have h34 : (ENNReal.ofReal (3 / 4) : ℝ≥0∞) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hev := (tendsto_order.1 hx).1 (ENNReal.ofReal (3 / 4)) h34
  obtain ⟨r, hr_ineq, hr_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨x - r, 2 * r, by positivity, ?_⟩
  have hball : Metric.closedBall x r = Set.Icc (x - r) (x - r + 2 * r) := by
    rw [Real.closedBall_eq_Icc]
    ring_nf
  have hvol_ball : volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) :=
    Real.volume_closedBall x r
  have h0 : volume (Metric.closedBall x r) ≠ 0 := by
    rw [hvol_ball]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have htop : volume (Metric.closedBall x r) ≠ ∞ := by
    rw [hvol_ball]
    exact ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (3 / 4) * volume (Metric.closedBall x r) ≤
      volume (s ∩ Metric.closedBall x r) :=
    ((ENNReal.lt_div_iff_mul_lt (.inl h0) (.inl htop)).mp hr_ineq).le
  rw [hvol_ball, ← ENNReal.ofReal_mul (by norm_num), hball] at hmul
  exact hmul

/-- **Tonelli convolution fiber minorization.** If measurable sets `E₁, E₂, S ⊆ ℝ` and
`c : ℝ≥0∞` satisfy `c ≤ volume {u ∈ E₁ | z - u ∈ E₂}` for every `z ∈ S`, then every measurable
function `f : ℝ → ℝ≥0∞` satisfies
`c * ∫⁻ z in S, f z ∂volume ≤ ∫⁻ u in E₁, (∫⁻ v in E₂, f (u + v) ∂volume) ∂volume`. -/
theorem mul_setLIntegral_le_setLIntegral_add_of_fiber_volume_ge
    {E₁ E₂ S : Set ℝ} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hS : MeasurableSet S)
    {c : ℝ≥0∞} (hc : ∀ z ∈ S, c ≤ volume {u ∈ E₁ | z - u ∈ E₂})
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    c * ∫⁻ z in S, f z ∂volume ≤
      ∫⁻ u in E₁, (∫⁻ v in E₂, f (u + v) ∂volume) ∂volume := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ E₁ ∧ p.2 - p.1 ∈ E₂}
  have hD : MeasurableSet D :=
    (measurable_fst hE₁).inter ((measurable_snd.sub measurable_fst) hE₂)
  have hswap :
      ∫⁻ u in E₁, (∫⁻ v in E₂, f (u + v) ∂volume) ∂volume =
        ∫⁻ z, f z * volume {u ∈ E₁ | z - u ∈ E₂} ∂volume := by
    calc
      ∫⁻ u in E₁, (∫⁻ v in E₂, f (u + v) ∂volume) ∂volume
        = ∫⁻ u, E₁.indicator (fun u ↦ ∫⁻ v, E₂.indicator (fun v ↦ f (u + v)) v ∂volume) u
            ∂volume := by
          simp_rw [← lintegral_indicator hE₂]
          rw [lintegral_indicator hE₁]
      _ = ∫⁻ u, ∫⁻ v, E₁.indicator (fun u ↦ E₂.indicator (fun v ↦ f (u + v)) v) u
            ∂volume ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ E₁ <;> simp [hu]
      _ = ∫⁻ u, ∫⁻ z, D.indicator (fun p ↦ f p.2) (u, z) ∂volume ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          rw [← lintegral_sub_right_eq_self
            (fun v ↦ E₁.indicator (fun u' ↦ E₂.indicator (fun w ↦ f (u' + w)) v) u) u]
          refine lintegral_congr fun z ↦ ?_
          by_cases hu : u ∈ E₁ <;> by_cases hz : z - u ∈ E₂ <;> simp [D, hu, hz]
      _ = ∫⁻ z, ∫⁻ u, D.indicator (fun p ↦ f p.2) (u, z) ∂volume ∂volume :=
          lintegral_lintegral_swap ((hf.comp measurable_snd).indicator hD).aemeasurable
      _ = ∫⁻ z, f z * volume {u ∈ E₁ | z - u ∈ E₂} ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          have hmz : MeasurableSet {u ∈ E₁ | z - u ∈ E₂} :=
            hE₁.inter ((measurable_const.sub measurable_id) hE₂)
          have heq : (fun u ↦ D.indicator (fun p ↦ f p.2) (u, z)) =
              {u ∈ E₁ | z - u ∈ E₂}.indicator (fun _ ↦ f z) := by
            ext u
            by_cases hu : u ∈ E₁ <;> by_cases hz : z - u ∈ E₂ <;> simp [D, hu, hz]
          rw [heq, lintegral_indicator hmz, setLIntegral_const]
  rw [hswap, ← lintegral_indicator hS]
  calc
    c * ∫⁻ z, S.indicator f z ∂volume
      = ∫⁻ z, S.indicator f z * c ∂volume := by
          rw [← lintegral_const_mul _ (hf.indicator hS)]
          exact lintegral_congr fun z ↦ mul_comm c (S.indicator f z)
    _ ≤ ∫⁻ z, f z * volume {u ∈ E₁ | z - u ∈ E₂} ∂volume := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ S
          · simp only [Set.indicator_of_mem hz]
            have hcz : c ≤ volume {u ∈ E₁ | z - u ∈ E₂} := hc z hz
            gcongr
          · simp [hz]

/-- **Overlap fiber lower bound for $\frac{3}{4}$-dense subintervals.** If measurable sets
`E₁ ⊆ [a₁, a₁ + η]` and `E₂ ⊆ [a₂, a₂ + η]` (`η > 0`) both have Lebesgue measure at least
`ENNReal.ofReal (3 / 4 * η)`, then for every
`z ∈ [a₁ + a₂ + 3 / 4 * η, a₁ + a₂ + 5 / 4 * η]`, the convolution fiber
`{u ∈ E₁ | z - u ∈ E₂}` has Lebesgue measure at least `ENNReal.ofReal (η / 4)`. -/
theorem volume_fiber_sub_ge_quarter_of_three_fourths {a₁ a₂ η : ℝ} (hη : 0 < η)
    {E₁ E₂ : Set ℝ} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hsub₁ : E₁ ⊆ Set.Icc a₁ (a₁ + η)) (hsub₂ : E₂ ⊆ Set.Icc a₂ (a₂ + η))
    (hm₁ : ENNReal.ofReal (3 / 4 * η) ≤ volume E₁)
    (hm₂ : ENNReal.ofReal (3 / 4 * η) ≤ volume E₂)
    {z : ℝ} (hz : z ∈ Set.Icc (a₁ + a₂ + 3 / 4 * η) (a₁ + a₂ + 5 / 4 * η)) :
    ENNReal.ofReal (η / 4) ≤ volume {u ∈ E₁ | z - u ∈ E₂} := by
  let J := Set.Icc (max a₁ (z - a₂ - η)) (min (a₁ + η) (z - a₂))
  have hJ_len : 3 / 4 * η ≤ min (a₁ + η) (z - a₂) - max a₁ (z - a₂ - η) := by
    rcases hz with ⟨hz1, hz2⟩
    rcases le_total a₁ (z - a₂ - η) with hmax | hmax <;>
      rcases le_total (a₁ + η) (z - a₂) with hmin | hmin <;>
      simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hmax, hmin] <;>
      linarith
  have hJ_vol : ENNReal.ofReal (3 / 4 * η) ≤ volume J := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hJ_len
  let A := Set.Icc a₁ (a₁ + η) \ E₁
  let F₂ := (fun u : ℝ ↦ z - u) ⁻¹' E₂
  let B := Set.Icc (z - a₂ - η) (z - a₂) \ F₂
  have hJ_sub : J ⊆ {u ∈ E₁ | z - u ∈ E₂} ∪ A ∪ B := by
    intro u ⟨hu1, hu2⟩
    by_cases he1 : u ∈ E₁
    · by_cases he2 : z - u ∈ E₂
      · exact Or.inl (Or.inl ⟨he1, he2⟩)
      · exact Or.inr ⟨⟨le_of_max_le_right hu1, le_of_le_min_right hu2⟩, he2⟩
    · exact Or.inl (Or.inr ⟨⟨le_of_max_le_left hu1, le_of_le_min_left hu2⟩, he1⟩)
  have hsdiff_le : ∀ {b c : ℝ} {E : Set ℝ}, c - b = η → MeasurableSet E → E ⊆ Set.Icc b c →
      ENNReal.ofReal (3 / 4 * η) ≤ volume E →
      volume (Set.Icc b c \ E) ≤ ENNReal.ofReal (η / 4) := by
    intro b c E hlen hEm hsub hm
    have hfin : volume E ≠ ∞ := ((measure_mono hsub).trans_lt (by simp [Real.volume_Icc])).ne
    rw [measure_sdiff hsub hEm.nullMeasurableSet hfin, Real.volume_Icc, hlen]
    calc
      ENNReal.ofReal η - volume E ≤ ENNReal.ofReal η - ENNReal.ofReal (3 / 4 * η) :=
        tsub_le_tsub_left hm _
      _ = ENNReal.ofReal (η - 3 / 4 * η) := (ENNReal.ofReal_sub η (by positivity)).symm
      _ = ENNReal.ofReal (η / 4) := by ring_nf
  have hA_vol : volume A ≤ ENNReal.ofReal (η / 4) := hsdiff_le (by ring) hE₁ hsub₁ hm₁
  have hF₂_sub : F₂ ⊆ Set.Icc (z - a₂ - η) (z - a₂) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hsub₂ hu
    exact ⟨by linarith, by linarith⟩
  have hF₂_vol : volume F₂ = volume E₂ := by
    have hfn : F₂ = ((-1 : ℝ) * ·) ⁻¹' ((z + ·) ⁻¹' E₂) := by
      ext u
      simp [F₂, sub_eq_add_neg]
    rw [hfn, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add]
    simp
  have hB_vol : volume B ≤ ENNReal.ofReal (η / 4) :=
    hsdiff_le (by ring) ((measurable_const.sub measurable_id) hE₂) hF₂_sub (hF₂_vol ▸ hm₂)
  have hsum_le : ENNReal.ofReal (3 / 4 * η) ≤
      volume {u ∈ E₁ | z - u ∈ E₂} + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
    calc
      ENNReal.ofReal (3 / 4 * η) ≤ volume J := hJ_vol
      _ ≤ volume ({u ∈ E₁ | z - u ∈ E₂} ∪ A ∪ B) := measure_mono hJ_sub
      _ ≤ volume ({u ∈ E₁ | z - u ∈ E₂} ∪ A) + volume B := measure_union_le _ _
      _ ≤ volume {u ∈ E₁ | z - u ∈ E₂} + volume A + volume B :=
        add_le_add_left (measure_union_le _ _) _
      _ ≤ volume {u ∈ E₁ | z - u ∈ E₂} + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
        gcongr
  have hsplit : ENNReal.ofReal (3 / 4 * η) =
      ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  rw [hsplit, add_assoc] at hsum_le
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp hsum_le

/-- **Stone's closed-interval Lebesgue minorization for spread-out measures.** Every finite
spread-out Borel measure `ν` on `ℝ` admits an exponent `m ≥ 1`, a constant `c > 0`, and a
nondegenerate closed interval `[α, β]` (`α < β`) such that
`ENNReal.ofReal c * ∫⁻ z in Set.Icc α β, f z ∂volume ≤ ∫⁻ z, f z ∂(ν.convolutionPower m)` for
every measurable `f : ℝ → ℝ≥0∞`. -/
theorem Measure.IsSpreadOut.exists_Icc_convolutionPower_lintegral_minorization
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν.IsSpreadOut) :
    ∃ m ≥ 1, ∃ c : ℝ, 0 < c ∧ ∃ α β : ℝ, α < β ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        ENNReal.ofReal c * ∫⁻ z in Set.Icc α β, f z ∂volume ≤
          ∫⁻ z, f z ∂(ν.convolutionPower m) := by
  obtain ⟨n, hn, ε₀, hε₀, s, hs, hpos, hminor⟩ :=
    hν.exists_convolutionPower_lintegral_minorization
  obtain ⟨a, η, hη, hE⟩ := exists_Icc_inter_volume_ge_three_fourths hs hpos
  let E := s ∩ Set.Icc a (a + η)
  have hE_meas : MeasurableSet E := hs.inter measurableSet_Icc
  let α := a + a + 3 / 4 * η
  let β := a + a + 5 / 4 * η
  have hαβ : α < β := by
    dsimp only [α, β]
    linarith
  refine ⟨n + n, by omega, ε₀ * ε₀ * (η / 4), by positivity, α, β, hαβ, fun f hf ↦ ?_⟩
  have hE_minor : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ENNReal.ofReal ε₀ * ∫⁻ x in E, g x ∂volume ≤ ∫⁻ x, g x ∂(ν.convolutionPower n) := by
    intro g hg
    have hsub_int : ∫⁻ x in E, g x ∂volume ≤ ∫⁻ x in s, g x ∂volume :=
      lintegral_mono_set Set.inter_subset_left
    exact (by gcongr : ENNReal.ofReal ε₀ * ∫⁻ x in E, g x ∂volume ≤
      ENNReal.ofReal ε₀ * ∫⁻ x in s, g x ∂volume).trans (hminor g hg)
  have hinner_meas : Measurable fun u : ℝ ↦ ∫⁻ v in E, f (u + v) ∂volume := by
    have heq : (fun u : ℝ ↦ ∫⁻ v in E, f (u + v) ∂volume) =
        fun u : ℝ ↦ ∫⁻ v, (Set.univ ×ˢ E).indicator (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (u, v)
          ∂volume := by
      ext u
      rw [← lintegral_indicator hE_meas]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ E <;> simp [hv]
    rw [heq]
    exact ((hf.comp measurable_add).indicator
      (MeasurableSet.univ.prod hE_meas)).lintegral_prod_right'
  have houter_meas : Measurable fun u : ℝ ↦ ∫⁻ v, f (u + v) ∂(ν.convolutionPower n) :=
    (hf.comp measurable_add).lintegral_prod_right'
  have htonelli := mul_setLIntegral_le_setLIntegral_add_of_fiber_volume_ge hE_meas hE_meas
    measurableSet_Icc (c := ENNReal.ofReal (η / 4))
    (fun z hz ↦ volume_fiber_sub_ge_quarter_of_three_fourths hη hE_meas hE_meas
      Set.inter_subset_right Set.inter_subset_right hE hE hz) hf
  calc
    ENNReal.ofReal (ε₀ * ε₀ * (η / 4)) * ∫⁻ z in Set.Icc α β, f z ∂volume
      = ENNReal.ofReal ε₀ * (ENNReal.ofReal ε₀ *
          (ENNReal.ofReal (η / 4) * ∫⁻ z in Set.Icc α β, f z ∂volume)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε₀.le, mul_assoc, mul_assoc]
    _ ≤ ENNReal.ofReal ε₀ * (ENNReal.ofReal ε₀ *
          ∫⁻ u in E, (∫⁻ v in E, f (u + v) ∂volume) ∂volume) := by
          gcongr
    _ = ENNReal.ofReal ε₀ * ∫⁻ u in E,
          ENNReal.ofReal ε₀ * (∫⁻ v in E, f (u + v) ∂volume) ∂volume := by
          rw [lintegral_const_mul _ hinner_meas]
    _ ≤ ENNReal.ofReal ε₀ * ∫⁻ u in E,
          (∫⁻ v, f (u + v) ∂(ν.convolutionPower n)) ∂volume := by
          gcongr _ * ?_
          exact setLIntegral_mono houter_meas fun u _ ↦
            hE_minor (fun v ↦ f (u + v)) (hf.comp (measurable_const_add u))
    _ ≤ ∫⁻ u, (∫⁻ v, f (u + v) ∂(ν.convolutionPower n)) ∂(ν.convolutionPower n) :=
          hE_minor _ houter_meas
    _ = ∫⁻ z, f z ∂(ν.convolutionPower (n + n)) := by
          rw [Measure.convolutionPower_add, Measure.lintegral_conv hf]

end MeasureTheory
