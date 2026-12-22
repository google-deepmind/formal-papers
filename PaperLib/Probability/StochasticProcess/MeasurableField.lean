module

public import PaperLib.Probability.StochasticProcess.Modification

import Mathlib.MeasureTheory.Function.Floor

/-!
# Jointly Measurable Modifications of Stochastically Continuous Random Fields

This module proves Doob's jointly measurable modification theorem for stochastically continuous
real-valued random fields on `EuclideanSpace ℝ (Fin d)` (for arbitrary `d : ℕ`), together with
joint measurability and uniform bounds for level-set indicator covariance functions:

1. **Dyadic Spatial Rounding on `EuclideanSpace ℝ (Fin d)`**:
   `ProbabilityTheory.dyadicFloorEuc` maps each point `t` to its dyadic floor grid point at
   resolution `2 ^ (-n)` in every coordinate, with measurability, countable range, explicit
   Euclidean error bound `Real.sqrt d * 2⁻¹ ^ n`, and convergence `tendsto_dyadicFloorEuc`.
2. **Uniform Continuity in Measure on Compact Sets**:
   `ProbabilityTheory.IsContinuousInMeasure.uniform_on_compact_dist` and
   `ProbabilityTheory.IsContinuousInMeasure.uniform_on_compact` upgrade pointwise stochastic
   continuity to uniform continuity in measure on compact subsets of metric/seminormed domains.
3. **Doob's Jointly Measurable Modification Theorem**:
   `ProbabilityTheory.exists_measurable_modification_of_isContinuousInMeasure` constructs a jointly
   measurable modification `Y` (`Measurable (Function.uncurry Y)`) for every stochastically
   continuous, sectionwise a.e.-measurable field `X : EuclideanSpace ℝ (Fin d) → Ω → ℝ`, by
   Borel–Cantelli convergence of dyadic spatial discretizations on expanding closed balls and
   annular shell gluing.
4. **Joint Measurability of Level-Set Indicator Covariances**:
   `ProbabilityTheory.abs_cov_indicator_le_one`,
   `ProbabilityTheory.measurable_field_cov_indicator_gt`,
   `ProbabilityTheory.measurable_integral_abs_cov_indicator_gt`,
   `ProbabilityTheory.integral_abs_cov_indicator_gt_nonneg`, and
   `ProbabilityTheory.integral_abs_cov_indicator_le_one` prove joint measurability and uniform
   `[0, 1]` bounds for level-set indicator covariances and their double threshold averages.
5. **Non-Vacuity and Sharpness Witnesses**:
   the diagonal indicator process on `(ℝ, gaussianReal 0 1)` viewed on `EuclideanSpace ℝ (Fin 1)`,
   continuous sample-path fields via Carathéodory joint measurability, and a deterministic step
   field failing stochastic continuity.

## Main declarations

* `ProbabilityTheory.dyadicFloorEuc`, `ProbabilityTheory.dyadicFloorEuc_def`,
  `ProbabilityTheory.dyadicFloorEuc_apply`, `ProbabilityTheory.measurable_dyadicFloorEuc`,
  `ProbabilityTheory.countable_range_dyadicFloorEuc`,
  `ProbabilityTheory.norm_dyadicFloorEuc_sub_le`, `ProbabilityTheory.tendsto_dyadicFloorEuc`:
  dyadic spatial rounding on `EuclideanSpace ℝ (Fin d)`.
* `ProbabilityTheory.IsContinuousInMeasure.uniform_on_compact_dist`,
  `ProbabilityTheory.IsContinuousInMeasure.uniform_on_compact`: uniform continuity in measure on
  compact subsets.
* `ProbabilityTheory.exists_measurable_modification_of_isContinuousInMeasure`: Doob's jointly
  measurable modification theorem on `EuclideanSpace ℝ (Fin d)`.
* `ProbabilityTheory.abs_cov_indicator_le_one`,
  `ProbabilityTheory.measurable_field_cov_indicator_gt`,
  `ProbabilityTheory.measurable_integral_abs_cov_indicator_gt`,
  `ProbabilityTheory.integral_abs_cov_indicator_gt_nonneg`,
  `ProbabilityTheory.integral_abs_cov_indicator_le_one`: joint measurability and `[0, 1]`
  bounds for level-set indicator covariance functions.
* `ProbabilityTheory.exists_measurable_modification_diagIndicatorProcess`,
  `ProbabilityTheory.exists_measurable_modification_of_ae_continuous`,
  `ProbabilityTheory.exists_measurable_modification_of_continuous`,
  `ProbabilityTheory.exists_not_isContinuousInMeasure_step`: non-vacuity and sharpness witnesses.

## References

* Vitaly Makogin, Evgeny Spodarev, *A short memory condition for infinitely divisible random
  fields*, arXiv:2407.09205 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Dyadic spatial rounding on `EuclideanSpace ℝ (Fin d)` -/

section DyadicFloorEuc

/-- Coordinatewise dyadic spatial rounding at level `n` on `EuclideanSpace ℝ (Fin d)`: each
coordinate `t i` is mapped to `⌊2 ^ n * t i⌋ * (2 ^ n)⁻¹`. -/
noncomputable def dyadicFloorEuc (d n : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹)

/-- Definitional expansion of `dyadicFloorEuc`. -/
theorem dyadicFloorEuc_def (d n : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    dyadicFloorEuc d n t =
      WithLp.toLp 2 (fun i : Fin d ↦ ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) :=
  rfl

/-- Coordinate evaluation formula for `dyadicFloorEuc`. -/
@[simp, grind =]
theorem dyadicFloorEuc_apply (d n : ℕ) (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dyadicFloorEuc d n t i = ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ :=
  rfl

/-- Dyadic spatial rounding `dyadicFloorEuc d n` is Borel measurable on
`EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_dyadicFloorEuc (d n : ℕ) : Measurable (dyadicFloorEuc d n) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hcoord : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ t i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  exact ((measurable_from_top.comp (Int.measurable_floor.comp
    (hcoord.const_mul ((2 : ℝ) ^ n)))).mul_const ((2 : ℝ) ^ n)⁻¹)

/-- The image of `dyadicFloorEuc d n` is countable. -/
theorem countable_range_dyadicFloorEuc (d n : ℕ) : (Set.range (dyadicFloorEuc d n)).Countable := by
  let lattice : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (fun i ↦ (k i : ℝ) * ((2 : ℝ) ^ n)⁻¹)
  refine (countable_range lattice).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨fun i ↦ ⌊(2 : ℝ) ^ n * t i⌋, rfl⟩

/-- Euclidean approximation error of `dyadicFloorEuc d n t`:
`‖dyadicFloorEuc d n t - t‖ ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n` for all `d : ℕ`, including `d = 0`. -/
theorem norm_dyadicFloorEuc_sub_le (d n : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    ‖dyadicFloorEuc d n t - t‖ ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcoord (i : Fin d) : ‖(dyadicFloorEuc d n t - t) i‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    rw [PiLp.sub_apply, dyadicFloorEuc_apply, Real.norm_eq_abs, abs_sub_comm]
    have hfl : ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * t i := Int.floor_le _
    have hceil : (2 : ℝ) ^ n * t i < ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hcancel : ((2 : ℝ) ^ n * t i) * ((2 : ℝ) ^ n)⁻¹ = t i := by
      rw [mul_comm ((2 : ℝ) ^ n) (t i), mul_inv_cancel_right₀ hpow_pos.ne']
    have hnonneg : 0 ≤ t i - ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      have hmul : ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤
          ((2 : ℝ) ^ n * t i) * ((2 : ℝ) ^ n)⁻¹ := by gcongr
      rw [hcancel] at hmul
      linarith
    have hupper : t i - ((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ)⁻¹ ^ n := by
      have hmul : ((2 : ℝ) ^ n * t i) * ((2 : ℝ) ^ n)⁻¹ ≤
          (((⌊(2 : ℝ) ^ n * t i⌋ : ℤ) : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ := by gcongr
      rw [hcancel, add_mul, one_mul] at hmul
      rw [inv_pow]
      linarith
    rwa [abs_of_nonneg hnonneg]
  have hsq : ‖dyadicFloorEuc d n t - t‖ ^ 2 ≤ (Real.sqrt d * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖(dyadicFloorEuc d n t - t) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact sq_le_sq' (by linarith [norm_nonneg ((dyadicFloorEuc d n t - t) i), hcoord i])
            (hcoord i)
      _ = (d : ℝ) * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt d * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Dyadic spatial approximations `dyadicFloorEuc d n t` converge to `t` as `n → ∞`. -/
theorem tendsto_dyadicFloorEuc (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ dyadicFloorEuc d n t) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt d * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
        (Real.sqrt d)
  exact squeeze_zero (fun n ↦ norm_nonneg _) (norm_dyadicFloorEuc_sub_le d · t) hlim

end DyadicFloorEuc

/-! ### Uniform continuity in measure on compact sets -/

section UniformOnCompact

/-- On any compact subset `K` of a pseudo-metric space `T`, a process `X : T → Ω → E` into a
pseudo-metric space `E` that is continuous in `P`-measure is uniformly continuous in `P`-measure
on `K`. -/
theorem IsContinuousInMeasure.uniform_on_compact_dist
    {T Ω E : Type*} [PseudoMetricSpace T] [PseudoMetricSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → E}
    (hX : IsContinuousInMeasure P X) {K : Set T} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ K, ∀ t ∈ K, dist s t < r → P {ω | ε ≤ dist (X s ω) (X t ω)} < δ := by
  classical
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hε2 : 0 < ε / 2 := half_pos hε
  have hloc (x : T) :
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : T, dist y x < ρ → P {ω | ε / 2 ≤ dist (X y ω) (X x ω)} < δ / 2 := by
    have htend := (isContinuousInMeasureAt_iff_dist.mp (hX x)) (ε / 2) hε2
    have hmem : {y : T | P {ω | ε / 2 ≤ dist (X y ω) (X x ω)} < δ / 2} ∈ 𝓝 x :=
      htend.eventually (Iio_mem_nhds hδ2)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨ρ, hρ, fun y hy ↦ hball hy⟩
  choose ρ hρ_pos hρ_bound using hloc
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (ρ x / 2) := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hρ_pos x))⟩
  obtain ⟨tset, -, ht_fin, ht_cov⟩ :=
    hK.elim_finite_subcover_image (fun x _ ↦ Metric.isOpen_ball) hcov
  let s : Finset T := ht_fin.toFinset
  have hs_cov : K ⊆ ⋃ x ∈ s, Metric.ball x (ρ x / 2) := by
    simpa only [s, Finite.mem_toFinset] using ht_cov
  by_cases hsne : s.Nonempty
  · refine ⟨s.inf' hsne (fun x ↦ ρ x / 2), ?_, fun u hu v hv huv ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro x _
      exact half_pos (hρ_pos x)
    · obtain ⟨x, hxs, hux⟩ := mem_iUnion₂.mp (hs_cov hu)
      have hux_lt : dist u x < ρ x / 2 := Metric.mem_ball.mp hux
      have hr_le : s.inf' hsne (fun y ↦ ρ y / 2) ≤ ρ x / 2 := Finset.inf'_le _ hxs
      have hux' : dist u x < ρ x := hux_lt.trans (half_lt_self (hρ_pos x))
      have hvx' : dist v x < ρ x := by
        calc
          dist v x ≤ dist v u + dist u x := dist_triangle v u x
          _ = dist u v + dist u x := by rw [dist_comm v u]
          _ < s.inf' hsne (fun y ↦ ρ y / 2) + ρ x / 2 := add_lt_add huv hux_lt
          _ ≤ ρ x / 2 + ρ x / 2 := add_le_add hr_le le_rfl
          _ = ρ x := add_halves (ρ x)
      have hsub : {ω | ε ≤ dist (X u ω) (X v ω)} ⊆
          {ω | ε / 2 ≤ dist (X u ω) (X x ω)} ∪ {ω | ε / 2 ≤ dist (X v ω) (X x ω)} := by
        intro ω hω
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
        have htri : dist (X u ω) (X v ω) < ε := by
          calc
            dist (X u ω) (X v ω) ≤ dist (X u ω) (X x ω) + dist (X x ω) (X v ω) :=
              dist_triangle _ _ _
            _ = dist (X u ω) (X x ω) + dist (X v ω) (X x ω) := by
              rw [dist_comm (X x ω) (X v ω)]
            _ < ε / 2 + ε / 2 := add_lt_add hnot.1 hnot.2
            _ = ε := add_halves ε
        exact (not_le_of_gt htri) hω
      calc
        P {ω | ε ≤ dist (X u ω) (X v ω)}
          ≤ P ({ω | ε / 2 ≤ dist (X u ω) (X x ω)} ∪ {ω | ε / 2 ≤ dist (X v ω) (X x ω)}) :=
            measure_mono hsub
        _ ≤ P {ω | ε / 2 ≤ dist (X u ω) (X x ω)} + P {ω | ε / 2 ≤ dist (X v ω) (X x ω)} :=
            measure_union_le _ _
        _ < δ / 2 + δ / 2 := ENNReal.add_lt_add (hρ_bound x u hux') (hρ_bound x v hvx')
        _ = δ := ENNReal.add_halves δ
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp (hs_cov hu)
    exact False.elim (hsne ⟨x, hx⟩)

/-- On any compact subset `K` of a seminormed additive commutative group `T` (in particular
`EuclideanSpace ℝ (Fin d)` for any `d : ℕ`), a real-valued process `X : T → Ω → ℝ` that is
continuous in `P`-measure is uniformly continuous in `P`-measure on `K`. -/
theorem IsContinuousInMeasure.uniform_on_compact
    {T Ω : Type*} [SeminormedAddCommGroup T] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsContinuousInMeasure P X) {K : Set T} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ K, ∀ t ∈ K, ‖s - t‖ < r → P {ω | ε ≤ |X s ω - X t ω|} < δ := by
  simpa only [dist_eq_norm, Real.dist_eq, Real.norm_eq_abs] using
    hX.uniform_on_compact_dist hK hε hδ

end UniformOnCompact

/-! ### Doob's jointly measurable modification theorem -/

section DoobMeasurableModification

private lemma measurable_comp_dyadicFloorEuc {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hf : ∀ t, Measurable (f t)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ f (dyadicFloorEuc d m p.1) p.2) := by
  intro s hs
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ f (dyadicFloorEuc d m p.1) p.2) ⁻¹' s =
      ⋃ q ∈ Set.range (dyadicFloorEuc d m), (dyadicFloorEuc d m ⁻¹' {q}) ×ˢ (f q ⁻¹' s) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_iUnion, mem_range, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨dyadicFloorEuc d m t, ⟨t, rfl⟩, rfl, h⟩, fun ⟨_, _, hq, h⟩ ↦ hq.symm ▸ h⟩
  rw [heq]
  refine MeasurableSet.biUnion (countable_range_dyadicFloorEuc d m) fun q _ ↦ ?_
  exact ((measurableSet_singleton q).preimage (measurable_dyadicFloorEuc d m)).prod (hf q hs)

/-- **Doob's jointly measurable modification theorem**: every real-valued random field
`X : EuclideanSpace ℝ (Fin d) → Ω → ℝ` (`d : ℕ`) that is sectionwise `P`-almost everywhere
measurable and continuous in `P`-measure admits a jointly measurable `P`-modification `Y`
(`Measurable (Function.uncurry Y)` and `IsModification P X Y`). -/
theorem exists_measurable_modification_of_isContinuousInMeasure
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hmeas : ∀ t, AEMeasurable (X t) P) (hcont : IsContinuousInMeasure P X) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (Function.uncurry Y) ∧ IsModification P X Y := by
  classical
  let X' : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun t ↦ (hmeas t).mk (X t)
  have hX'_meas : ∀ t, Measurable (X' t) := fun t ↦ (hmeas t).measurable_mk
  have hXX' : IsModification P X X' := fun t ↦ (hmeas t).ae_eq_mk
  have hX'_cont : IsContinuousInMeasure P X' := hXX'.isContinuousInMeasure_iff.mp hcont
  have hgrid (M k : ℕ) :
      ∃ n : ℕ, ∀ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ),
        P {ω | (2 : ℝ)⁻¹ ^ k ≤ |X' (dyadicFloorEuc d n t) ω - X' t ω|} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ((M : ℝ) + 1)
    have hB : IsCompact B := isCompact_closedBall 0 ((M : ℝ) + 1)
    obtain ⟨r, hr_pos, hr_bound⟩ := hX'_cont.uniform_on_compact hB
      (ε := (2 : ℝ)⁻¹ ^ k) (by positivity) (δ := (2 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
    set η : ℝ := min 1 r
    have hη_pos : 0 < η := lt_min zero_lt_one hr_pos
    obtain ⟨n, hn_lt⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η / (Real.sqrt d + 1))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hsqrt_lt : Real.sqrt d * (2 : ℝ)⁻¹ ^ n < η := by
      have hsd1 : 0 < Real.sqrt d + 1 := by positivity
      calc
        Real.sqrt d * (2 : ℝ)⁻¹ ^ n ≤ (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ n := by
          gcongr
          linarith
        _ < (Real.sqrt d + 1) * (η / (Real.sqrt d + 1)) :=
          mul_lt_mul_of_pos_left hn_lt hsd1
        _ = η := mul_div_cancel₀ η hsd1.ne'
    refine ⟨n, fun t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    have htB : t ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hfl_dist : ‖dyadicFloorEuc d n t - t‖ < η :=
      (norm_dyadicFloorEuc_sub_le d n t).trans_lt hsqrt_lt
    have hflB : dyadicFloorEuc d n t ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt <| calc
        ‖dyadicFloorEuc d n t‖ = ‖(dyadicFloorEuc d n t - t) + t‖ := by simp
        _ ≤ ‖dyadicFloorEuc d n t - t‖ + ‖t‖ := norm_add_le _ _
        _ < 1 + (M : ℝ) := add_lt_add_of_lt_of_le (hfl_dist.trans_le (min_le_left 1 r)) ht
        _ = (M : ℝ) + 1 := add_comm 1 (M : ℝ)
    exact (hr_bound (dyadicFloorEuc d n t) hflB t htB
      (hfl_dist.trans_le (min_le_right 1 r))).le
  choose n hn_bound using hgrid
  let Yloc : ℕ → EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun M t ω ↦
    (Filter.liminf (fun k ↦ (X' (dyadicFloorEuc d (n M k) t) ω : EReal)) atTop).toReal
  have hYloc_meas (M : ℕ) : Measurable (Function.uncurry (Yloc M)) := by
    have hterm (k : ℕ) :
        Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
          (X' (dyadicFloorEuc d (n M k) p.1) p.2 : EReal)) :=
      (measurable_comp_dyadicFloorEuc hX'_meas).coe_real_ereal
    exact (Measurable.liminf hterm).ereal_toReal
  have hYloc_ae (M : ℕ) {t : EuclideanSpace ℝ (Fin d)}
      (ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M : ℝ)) :
      Yloc M t =ᵐ[P] X' t := by
    let E : ℕ → Set Ω := fun k ↦
      {ω | (2 : ℝ)⁻¹ ^ k ≤ |X' (dyadicFloorEuc d (n M k) t) ω - X' t ω|}
    have hsum_ne_top : (∑' k : ℕ, P (E k)) ≠ ∞ := by
      have hgeom : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k) < ∞ :=
        tsum_geometric_lt_top.mpr (by norm_num)
      exact ((tsum_le_tsum (fun k ↦ hn_bound M k t ht)).trans_lt hgeom).ne
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    have hbound : ∀ᶠ k in atTop, |X' (dyadicFloorEuc d (n M k) t) ω - X' t ω| ≤ (2 : ℝ)⁻¹ ^ k := by
      filter_upwards [hω] with k hk
      exact le_of_not_ge hk
    have hlim_pow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hlim_abs :
        Tendsto (fun k ↦ |X' (dyadicFloorEuc d (n M k) t) ω - X' t ω|) atTop (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) hbound hlim_pow
    have hlim_real : Tendsto (fun k ↦ X' (dyadicFloorEuc d (n M k) t) ω) atTop (𝓝 (X' t ω)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim_abs)
    have hlim_ereal :
        Tendsto (fun k ↦ (X' (dyadicFloorEuc d (n M k) t) ω : EReal)) atTop (𝓝 (X' t ω : EReal)) :=
      (continuous_coe_real_ereal.tendsto (X' t ω)).comp hlim_real
    simp only [Yloc, hlim_ereal.liminf_eq, EReal.toReal_coe]
  let Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun t ω ↦ Yloc (Nat.ceil ‖t‖) t ω
  refine ⟨Y, ?_, fun t ↦ ?_⟩
  · intro s hs
    have hshell : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ Nat.ceil ‖p.1‖) :=
      Nat.measurable_ceil.comp (continuous_norm.measurable.comp measurable_fst)
    have heq : Function.uncurry Y ⁻¹' s =
        ⋃ M : ℕ, ((fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ Nat.ceil ‖p.1‖) ⁻¹' {M}) ∩
          (Function.uncurry (Yloc M) ⁻¹' s) := by
      ext ⟨t, ω⟩
      simp [Y, Function.uncurry]
    rw [heq]
    refine MeasurableSet.iUnion fun M ↦ ?_
    exact ((measurableSet_singleton M).preimage hshell).inter (hYloc_meas M hs)
  · have ht : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((Nat.ceil ‖t‖ : ℕ) : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Nat.le_ceil ‖t‖
    exact (hXX' t).trans (hYloc_ae (Nat.ceil ‖t‖) ht).symm

end DoobMeasurableModification

/-! ### Joint measurability and bounds for level-set indicator covariances -/

section IndicatorCovariance

private lemma cov_indicator_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[Set.indicator A 1, Set.indicator B 1; P] = P.real (A ∩ B) - P.real A * P.real B := by
  have h1A : MemLp (Set.indicator A (1 : Ω → ℝ)) 2 P :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr (measure_ne_top P A))
  have h1B : MemLp (Set.indicator B (1 : Ω → ℝ)) 2 P :=
    memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr (measure_ne_top P B))
  have hmul : (Set.indicator A (1 : Ω → ℝ)) * (Set.indicator B (1 : Ω → ℝ)) =
      Set.indicator (A ∩ B) 1 := by
    ext ω
    by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
  rw [covariance_eq_sub h1A h1B, hmul, integral_indicator_one (hA.inter hB),
    integral_indicator_one hA, integral_indicator_one hB]

/-- For any measurable events `A, B : Set Ω` on a probability space `(Ω, P)`, the absolute value of
the covariance of their indicator random variables satisfies `|cov[1_A, 1_B; P]| ≤ 1`. -/
theorem abs_cov_indicator_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |cov[Set.indicator A 1, Set.indicator B 1; P]| ≤ 1 := by
  rw [cov_indicator_eq hA hB]
  have hprob_le (s : Set Ω) : P.real s ≤ 1 :=
    (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hAB0 : 0 ≤ P.real (A ∩ B) := measureReal_nonneg
  have hAB1 : P.real (A ∩ B) ≤ 1 := hprob_le (A ∩ B)
  have hA0 : 0 ≤ P.real A := measureReal_nonneg
  have hA1 : P.real A ≤ 1 := hprob_le A
  have hB0 : 0 ≤ P.real B := measureReal_nonneg
  have hB1 : P.real B ≤ 1 := hprob_le B
  have hprod0 : 0 ≤ P.real A * P.real B := mul_nonneg hA0 hB0
  have hprod1 : P.real A * P.real B ≤ 1 := (mul_le_of_le_one_left hB0 hA1).trans hB1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `X : ι → Ω → ℝ` is jointly measurable (`Measurable (Function.uncurry X)`), then for every
fixed `t₀ : ι`, the level-set indicator covariance map
`(t, u, v) ↦ cov[1_{u < X t}, 1_{v < X t₀}; P]` is jointly measurable on `ι × ℝ × ℝ`. -/
theorem measurable_field_cov_indicator_gt
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : Measurable (Function.uncurry X)) (t₀ : ι) :
    Measurable (fun p : ι × ℝ × ℝ ↦
      cov[Set.indicator {ω | p.2.1 < X p.1 ω} 1,
        Set.indicator {ω | p.2.2 < X t₀ ω} 1; P]) := by
  let S₁ : Set ((ι × ℝ × ℝ) × Ω) := {q | q.1.2.1 < X q.1.1 q.2}
  let S₂ : Set ((ι × ℝ × ℝ) × Ω) := {q | q.1.2.2 < X t₀ q.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_lt
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
    (hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hS₂ : MeasurableSet S₂ := measurableSet_lt
    (measurable_snd.comp (measurable_snd.comp measurable_fst))
    ((hX.comp measurable_prodMk_left).comp measurable_snd)
  have hformula (p : ι × ℝ × ℝ) :
      cov[Set.indicator {ω | p.2.1 < X p.1 ω} 1,
        Set.indicator {ω | p.2.2 < X t₀ ω} 1; P] =
        (P (Prod.mk p ⁻¹' (S₁ ∩ S₂))).toReal -
          (P (Prod.mk p ⁻¹' S₁)).toReal * (P (Prod.mk p ⁻¹' S₂)).toReal :=
    cov_indicator_eq (hS₁.preimage measurable_prodMk_left) (hS₂.preimage measurable_prodMk_left)
  simp_rw [hformula]
  exact ((measurable_measure_prodMk_left (hS₁.inter hS₂)).ennreal_toReal).sub
    (((measurable_measure_prodMk_left hS₁).ennreal_toReal).mul
      ((measurable_measure_prodMk_left hS₂).ennreal_toReal))

private lemma stronglyMeasurable_inner_abs_cov_indicator_gt
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [SFinite μ]
    {X : ι → Ω → ℝ} (hX : Measurable (Function.uncurry X)) (t₀ : ι) :
    StronglyMeasurable (fun q : ι × ℝ ↦
      ∫ v, |cov[Set.indicator {ω | q.2 < X q.1 ω} 1,
        Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ) := by
  have hcov : Measurable (fun p : ι × ℝ × ℝ ↦
      |cov[Set.indicator {ω | p.2.1 < X p.1 ω} 1,
        Set.indicator {ω | p.2.2 < X t₀ ω} 1; P]|) :=
    continuous_abs.measurable.comp (measurable_field_cov_indicator_gt hX t₀)
  exact (hcov.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    |>.integral_prod_right'

/-- If `X : ι → Ω → ℝ` is jointly measurable, then for any `s`-finite measure `μ` on `ℝ` (in
particular any probability measure) and fixed `t₀ : ι`, the double threshold average
`t ↦ ∫ u, ∫ v, |cov[1_{u < X t}, 1_{v < X t₀}; P]| ∂μ ∂μ` is measurable on `ι`. -/
theorem measurable_integral_abs_cov_indicator_gt
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [SFinite μ]
    {X : ι → Ω → ℝ} (hX : Measurable (Function.uncurry X)) (t₀ : ι) :
    Measurable (fun t : ι ↦
      ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ ∂μ) :=
  (stronglyMeasurable_inner_abs_cov_indicator_gt hX t₀).integral_prod_right'.measurable

/-- The double threshold average of `|cov[1_{u < X t}, 1_{v < X t₀}; P]|` is nonnegative. -/
theorem integral_abs_cov_indicator_gt_nonneg
    {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ}
    {X : ι → Ω → ℝ} (t₀ t : ι) :
    0 ≤ ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
      Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ ∂μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- Under a probability measure `μ` on `ℝ`, the double threshold average
`∫ u, ∫ v, |cov[1_{u < X t}, 1_{v < X t₀}; P]| ∂μ ∂μ` is bounded above by `1`. -/
theorem integral_abs_cov_indicator_le_one
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : Measurable (Function.uncurry X)) (t₀ t : ι) :
    ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
      Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ ∂μ ≤ 1 := by
  have hX_t : Measurable (X t) := hX.comp measurable_prodMk_left
  have hX_t0 : Measurable (X t₀) := hX.comp measurable_prodMk_left
  have hcov_le (u v : ℝ) :
      |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]| ≤ 1 :=
    abs_cov_indicator_le_one (measurableSet_lt measurable_const hX_t)
      (measurableSet_lt measurable_const hX_t0)
  have hcov_meas : Measurable (fun p : ι × ℝ × ℝ ↦
      |cov[Set.indicator {ω | p.2.1 < X p.1 ω} 1,
        Set.indicator {ω | p.2.2 < X t₀ ω} 1; P]|) :=
    continuous_abs.measurable.comp (measurable_field_cov_indicator_gt hX t₀)
  have hinner_meas (u : ℝ) :
      Measurable (fun v : ℝ ↦
        |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]|) :=
    hcov_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hinner_int (u : ℝ) :
      Integrable (fun v : ℝ ↦
        |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]|) μ :=
    Integrable.of_bound (hinner_meas u).aestronglyMeasurable 1
      (.of_forall fun v ↦ by simpa [Real.norm_eq_abs, abs_abs] using hcov_le u v)
  have hinner_le (u : ℝ) :
      ∫ v, |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ ≤ 1 := by
    calc
      ∫ v, |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ
        ≤ ∫ _v : ℝ, (1 : ℝ) ∂μ := integral_mono (hinner_int u) (integrable_const 1) (hcov_le u)
      _ = 1 := by simp
  have houter_meas :
      Measurable (fun u : ℝ ↦
        ∫ v, |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ) :=
    (stronglyMeasurable_inner_abs_cov_indicator_gt hX t₀).measurable.comp measurable_prodMk_left
  have houter_int :
      Integrable (fun u : ℝ ↦
        ∫ v, |cov[Set.indicator {ω | u < X t ω} 1, Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ) μ :=
    Integrable.of_bound houter_meas.aestronglyMeasurable 1
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact hinner_le u)
  calc
    ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X t₀ ω} 1; P]| ∂μ ∂μ
      ≤ ∫ _u : ℝ, (1 : ℝ) ∂μ := integral_mono houter_int (integrable_const 1) hinner_le
    _ = 1 := by simp

end IndicatorCovariance

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness on `(ℝ, gaussianReal 0 1)`**: the diagonal indicator process
`X t ω = 1_{t 0 = ω}` viewed on `EuclideanSpace ℝ (Fin 1)` is stochastically continuous under
`gaussianReal 0 1` and admits a jointly measurable modification. -/
theorem exists_measurable_modification_diagIndicatorProcess :
    let X : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun t ω ↦ if t 0 = ω then (1 : ℝ) else 0
    IsContinuousInMeasure (gaussianReal 0 1) X ∧
      ∃ Y : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
        Measurable (Function.uncurry Y) ∧ IsModification (gaussianReal 0 1) X Y := by
  let X : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun t ω ↦ if t 0 = ω then (1 : ℝ) else 0
  let P : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hmod0 : IsModification P X (fun _ _ ↦ (0 : ℝ)) := fun t ↦ by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_singleton (t 0))
    by_contra hne
    exact hω (ite_eq_right (Ne.symm hne))
  have hcont : IsContinuousInMeasure P X :=
    hmod0.isContinuousInMeasure_iff.mpr (isContinuousInMeasure_const (0 : ℝ → ℝ))
  have hmeas : ∀ t : EuclideanSpace ℝ (Fin 1), AEMeasurable (X t) P := fun t ↦ by
    have hs : MeasurableSet {ω : ℝ | t 0 = ω} := by
      have heq : {ω : ℝ | t 0 = ω} = {t 0} := by
        ext ω
        simp [eq_comm]
      rw [heq]
      exact measurableSet_singleton (t 0)
    have hm : Measurable (X t) := Measurable.ite hs measurable_const measurable_const
    exact hm.aemeasurable
  exact ⟨hcont, exists_measurable_modification_of_isContinuousInMeasure hmeas hcont⟩

/-- **Almost surely continuous sample-path witness**: any field
`X : EuclideanSpace ℝ (Fin d) → Ω → ℝ` that is sectionwise `P`-almost surely measurable and has
`P`-almost surely continuous sample paths admits a jointly measurable `P`-modification `Y`
(whose paths are everywhere continuous). -/
theorem exists_measurable_modification_of_ae_continuous
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (Function.uncurry Y) ∧ IsModification P X Y := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  let bad : Set Ω := {ω | ¬ Continuous (X · ω)} ∪ ⋃ q ∈ D, {ω | X q ω ≠ (hmeas q).mk (X q) ω}
  have hbad_null : P bad = 0 := by
    refine measure_union_null (ae_iff.mp hcont) ?_
    exact (measure_biUnion_null_iff hDc).mpr fun q _ ↦ ae_iff.mp (hmeas q).ae_eq_mk
  let N : Set Ω := toMeasurable P bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P bad
  have hbad_sub : bad ⊆ N := subset_toMeasurable P bad
  have hN_null : P N = 0 := by simpa [N] using hbad_null
  let Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X t ω
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : ω ∈ N
    · simpa [Y, hω] using continuous_const
    · have hω_cont : Continuous (X · ω) := by
        by_contra hc
        exact hω (hbad_sub (Or.inl hc))
      simpa [Y, hω] using hω_cont
  have hY_meas (t : EuclideanSpace ℝ (Fin d)) : Measurable (Y t) := by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (hDd.closure_eq.symm ▸ mem_univ t)
    let f : ℕ → Ω → ℝ := fun k ω ↦ if ω ∈ N then 0 else (hmeas (seq k)).mk (X (seq k)) ω
    have hf_meas (k : ℕ) : Measurable (f k) :=
      Measurable.ite hN_meas measurable_const (hmeas (seq k)).measurable_mk
    refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ N
    · simp [Y, f, hω]
    · have hω_cont : Continuous (X · ω) := by
        by_contra hc
        exact hω (hbad_sub (Or.inl hc))
      have hω_eq (k : ℕ) : f k ω = X (seq k) ω := by
        have hmk : X (seq k) ω = (hmeas (seq k)).mk (X (seq k)) ω := by
          by_contra hne
          exact hω (hbad_sub (Or.inr (mem_biUnion (hseq_mem k) hne)))
        simp [f, hω, hmk]
      simpa [Y, hω, hω_eq, Function.comp_def] using (hω_cont.tendsto t).comp hseq_lim
  refine ⟨Y, measurable_uncurry_of_continuous_of_measurable hY_cont hY_meas, fun t ↦ ?_⟩
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hN_null
  by_contra hnot
  exact hω (ite_eq_right hnot).symm

/-- **Continuous sample-path witness**: any field `X : EuclideanSpace ℝ (Fin d) → Ω → ℝ` that is
sectionwise `P`-almost surely measurable with continuous sample paths admits a jointly measurable
`P`-modification. -/
theorem exists_measurable_modification_of_continuous
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hmeas : ∀ t, AEMeasurable (X t) P)
    (hcont : ∀ ω, Continuous (X · ω)) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (Function.uncurry Y) ∧ IsModification P X Y :=
  exists_measurable_modification_of_ae_continuous hmeas (.of_forall hcont)

/-- **Sharpness counterexample**: on any probability space `(Ω, P)`, the deterministic spatial step
field `X t _ = 1_{t = 0}` on `EuclideanSpace ℝ (Fin 1)` is sectionwise measurable yet fails
continuity in `P`-measure at `0` (and hence globally). -/
theorem exists_not_isContinuousInMeasure_step
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    let X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ := fun t _ ↦ if t = 0 then (1 : ℝ) else 0
    (∀ t, Measurable (X t)) ∧ ¬ IsContinuousInMeasureAt P X 0 ∧ ¬ IsContinuousInMeasure P X := by
  classical
  let X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ := fun t _ ↦ if t = 0 then (1 : ℝ) else 0
  have hmeas (t : EuclideanSpace ℝ (Fin 1)) : Measurable (X t) := measurable_const
  have hnot0 : ¬ IsContinuousInMeasureAt P X 0 := by
    intro hcont
    have hlim := (isContinuousInMeasureAt_iff_dist.mp hcont) (1 / 2) (by positivity)
    let ts : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / (n + 1))
    have hts_lim : Tendsto ts atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm (n : ℕ) : ‖ts n - 0‖ = (1 : ℝ) / (n + 1) := by
        rw [sub_zero, EuclideanSpace.norm_eq]
        simp only [ts, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, one_div]
        exact Real.sqrt_sq (by positivity)
      simp_rw [hnorm]
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hp := hlim.comp hts_lim
    have h1 : (fun n : ℕ ↦ P {ω | (1 / 2 : ℝ) ≤ dist (X (ts n) ω) (X 0 ω)}) = fun _ ↦ 1 := by
      ext n
      have hne : ts n ≠ 0 := by
        intro heq
        have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
        have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
        simp [ts] at h0
        linarith
      have hset : {ω | (1 / 2 : ℝ) ≤ dist (X (ts n) ω) (X 0 ω)} = univ := by
        ext ω
        simp only [X, ite_eq_right hne, ite_true, dist_zero_left, norm_one, mem_ofPred_eq,
          mem_univ, iff_true]
        norm_num
      rw [hset, measure_univ]
    rw [Function.comp_def, h1] at hp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hp)
  exact ⟨hmeas, hnot0, fun hglob ↦ hnot0 (hglob 0)⟩

end Witnesses

end ProbabilityTheory
