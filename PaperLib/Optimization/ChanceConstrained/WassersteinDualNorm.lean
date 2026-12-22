module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Wasserstein Ambiguity Balls and Bi-Affine Dual-Norm Robustification

Foundational definitions and theorems for distributionally robust chance-constrained optimization:

1. **Wasserstein ambiguity balls**: `ChanceConstrained.wassersteinAmbiguityBall` and
   `ChanceConstrained.empiricalWassersteinBall` built on `TauCeti.wassersteinEDist` and
   `TauCeti.Probability.empiricalFiniteMeasure`, with radius and support monotonicity,
   self-membership, nonemptiness, zero-radius singleton collapse on Polish Borel spaces, and
   nontrivial Dirac/empirical witnesses on `ℝ`.
2. **Closed-ball worst-case robustification**: `ChanceConstrained.ballUpperBound` over
   `Metric.closedBall` with totalized-`sSup` domain guards, monotonicity in radius, and
   zero-radius collapse on metric spaces.
3. **Bi-affine evaluation and dual-norm reformulations**: `ChanceConstrained.biaffineEval`,
   `ChanceConstrained.biaffineDualUpper`, finite-dimensional Hölder inequality
   `ChanceConstrained.abs_dotProduct_le_piLp_norm_mul` on `PiLp`, exact worst-case perturbations
   and attainment over `ℓ₁` and `ℓ∞` balls (`ChanceConstrained.worstCasePerturbationL1`,
   `ChanceConstrained.worstCasePerturbationLInf`), and the linear epigraph reformulation for
   `ℓ₁ / ℓ∞`.

## Main declarations

- `ChanceConstrained.wassersteinAmbiguityBall`,
  `ChanceConstrained.empiricalWassersteinBall`,
  `ChanceConstrained.wassersteinAmbiguityBall_mono_radius`,
  `ChanceConstrained.wassersteinAmbiguityBall_mono_support`,
  `ChanceConstrained.self_mem_wassersteinAmbiguityBall`,
  `ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall`,
  `ChanceConstrained.empiricalWassersteinBall_nonempty`,
  `ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton`,
  `ChanceConstrained.empiricalWassersteinBall_zero_eq_singleton`.
- `ChanceConstrained.ballUpperBound`,
  `ChanceConstrained.le_ballUpperBound_of_mem_closedBall`,
  `ChanceConstrained.le_ballUpperBound_self`,
  `ChanceConstrained.ballUpperBound_le_iff`,
  `ChanceConstrained.ballUpperBound_mono_rho`,
  `ChanceConstrained.ballUpperBound_zero`.
- `ChanceConstrained.biaffineEval`,
  `ChanceConstrained.biaffineDualUpper`,
  `ChanceConstrained.abs_dotProduct_le_piLp_norm_mul`,
  `ChanceConstrained.biaffineEval_le_biaffineDualUpper`,
  `ChanceConstrained.biaffineDualUpper_zero`,
  `ChanceConstrained.biaffineDualUpper_mono_rho`,
  `ChanceConstrained.biaffineEval_le_biaffineDualUpper_self`.
- `ChanceConstrained.worstCasePerturbationL1`,
  `ChanceConstrained.dist_toLp_one_worstCasePerturbationL1_le`,
  `ChanceConstrained.biaffineEval_worstCasePerturbationL1`,
  `ChanceConstrained.isGreatest_biaffineEval_over_l1Ball`,
  `ChanceConstrained.ballUpperBound_biaffineEval_l1_eq_top`.
- `ChanceConstrained.worstCasePerturbationLInf`,
  `ChanceConstrained.dist_toLp_top_worstCasePerturbationLInf_le`,
  `ChanceConstrained.biaffineEval_worstCasePerturbationLInf`,
  `ChanceConstrained.isGreatest_biaffineEval_over_lInfBall`,
  `ChanceConstrained.ballUpperBound_biaffineEval_lInf_eq_one`.
- `ChanceConstrained.biaffineDualUpper_top_le_iff_exists`,
  `ChanceConstrained.biaffineDualUpper_top_le_iff_exists_forall_abs_le`.
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory
open scoped ENNReal

/-! ### Wasserstein ambiguity balls -/

section WassersteinBalls

/-- The `r`-Wasserstein ambiguity ball of radius `ρ` centered at `μ₀` and supported on `S`:
the set of probability measures `P` with `P Sᶜ = 0` and
`TauCeti.wassersteinEDist r P μ₀ ≤ ENNReal.ofReal ρ`. -/
def wassersteinAmbiguityBall {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    (r : ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ) (ρ : ℝ) : Set (Measure Ξ) :=
  {P | IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
    TauCeti.wassersteinEDist r P μ₀ ≤ ENNReal.ofReal ρ}

/-- Definitional unfolding of `wassersteinAmbiguityBall`. -/
theorem wassersteinAmbiguityBall_def {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    (r : ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ) (ρ : ℝ) :
    wassersteinAmbiguityBall r S μ₀ ρ =
      {P | IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
        TauCeti.wassersteinEDist r P μ₀ ≤ ENNReal.ofReal ρ} :=
  rfl

/-- Membership characterization for `wassersteinAmbiguityBall`. -/
@[simp, grind =]
theorem mem_wassersteinAmbiguityBall_iff {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {r : ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ} {ρ : ℝ} {P : Measure Ξ} :
    P ∈ wassersteinAmbiguityBall r S μ₀ ρ ↔
      IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
        TauCeti.wassersteinEDist r P μ₀ ≤ ENNReal.ofReal ρ :=
  Iff.rfl

/-- The empirical `r`-Wasserstein ambiguity ball of radius `ρ` centered at the empirical measure
of `ξ : Fin n → Ξ` and supported on `S`. -/
noncomputable def empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {n : ℕ} (r : ℝ≥0∞) (S : Set Ξ) (ξ : Fin n → Ξ) (ρ : ℝ) : Set (Measure Ξ) :=
  wassersteinAmbiguityBall r S
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ρ

/-- Definitional unfolding of `empiricalWassersteinBall`. -/
theorem empiricalWassersteinBall_def {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {n : ℕ} (r : ℝ≥0∞) (S : Set Ξ) (ξ : Fin n → Ξ) (ρ : ℝ) :
    empiricalWassersteinBall r S ξ ρ =
      wassersteinAmbiguityBall r S
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ρ :=
  rfl

/-- Membership characterization for `empiricalWassersteinBall`. -/
@[simp, grind =]
theorem mem_empiricalWassersteinBall_iff {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {n : ℕ} {r : ℝ≥0∞} {S : Set Ξ} {ξ : Fin n → Ξ} {ρ : ℝ} {P : Measure Ξ} :
    P ∈ empiricalWassersteinBall r S ξ ρ ↔
      IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
        TauCeti.wassersteinEDist r P
          (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ≤ ENNReal.ofReal ρ :=
  Iff.rfl

/-- Monotonicity of `wassersteinAmbiguityBall` in the radius `ρ`. -/
theorem wassersteinAmbiguityBall_mono_radius {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] (r : ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    wassersteinAmbiguityBall r S μ₀ ρ₁ ⊆ wassersteinAmbiguityBall r S μ₀ ρ₂ := fun _ hP ↦
  ⟨hP.1, hP.2.1, hP.2.2.trans (ENNReal.ofReal_le_ofReal hρ)⟩

/-- Monotonicity of `wassersteinAmbiguityBall` in the support set `S`. -/
theorem wassersteinAmbiguityBall_mono_support {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] (r : ℝ≥0∞) {S₁ S₂ : Set Ξ} (μ₀ : Measure Ξ) (ρ : ℝ)
    (hS : S₁ ⊆ S₂) :
    wassersteinAmbiguityBall r S₁ μ₀ ρ ⊆ wassersteinAmbiguityBall r S₂ μ₀ ρ := fun _ hP ↦
  ⟨hP.1, measure_mono_null (Set.compl_subset_compl.mpr hS) hP.2.1, hP.2.2⟩

/-- Monotonicity of `empiricalWassersteinBall` in the radius `ρ`. -/
theorem empiricalWassersteinBall_mono_radius {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {n : ℕ} (r : ℝ≥0∞) (S : Set Ξ) (ξ : Fin n → Ξ) {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    empiricalWassersteinBall r S ξ ρ₁ ⊆ empiricalWassersteinBall r S ξ ρ₂ :=
  wassersteinAmbiguityBall_mono_radius r S _ hρ

/-- Monotonicity of `empiricalWassersteinBall` in the support set `S`. -/
theorem empiricalWassersteinBall_mono_support {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {n : ℕ} (r : ℝ≥0∞) {S₁ S₂ : Set Ξ} (ξ : Fin n → Ξ) (ρ : ℝ)
    (hS : S₁ ⊆ S₂) :
    empiricalWassersteinBall r S₁ ξ ρ ⊆ empiricalWassersteinBall r S₂ ξ ρ :=
  wassersteinAmbiguityBall_mono_support r _ ρ hS

/-- Any probability measure concentrated on `S` belongs to the Wasserstein ambiguity ball
centered at itself, for every radius `ρ : ℝ`. -/
theorem self_mem_wassersteinAmbiguityBall {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] (r : ℝ≥0∞) (S : Set Ξ)
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (ρ : ℝ) (hμ₀ : μ₀ Sᶜ = 0) :
    μ₀ ∈ wassersteinAmbiguityBall r S μ₀ ρ := by
  refine ⟨inferInstance, hμ₀, ?_⟩
  rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  exact zero_le

/-- For `0 < n` and sample points in a measurable set `S`, the empirical measure belongs to the
empirical Wasserstein ambiguity ball centered at itself. -/
theorem empiricalMeasure_mem_empiricalWassersteinBall_of_measurableSet {Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [SecondCountableTopology Ξ]
    [OpensMeasurableSpace Ξ] {n : ℕ} (r : ℝ≥0∞) {S : Set Ξ} (hS : MeasurableSet S)
    (ξ : Fin n → Ξ) (ρ : ℝ) (hn : 0 < n) (hξ : ∀ i, ξ i ∈ S) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ∈
      empiricalWassersteinBall r S ξ ρ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine self_mem_wassersteinAmbiguityBall r S _ ρ ?_
  rw [TauCeti.Probability.empiricalFiniteMeasure_apply hS.compl]
  simp [Set.indicator_of_notMem, hξ]

/-- For `0 < n` and sample points in `S` on a space with measurable singletons, the empirical
measure belongs to the empirical Wasserstein ambiguity ball centered at itself. -/
theorem empiricalMeasure_mem_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {n : ℕ} (r : ℝ≥0∞) (S : Set Ξ) (ξ : Fin n → Ξ) (ρ : ℝ)
    (hn : 0 < n) (hξ : ∀ i, ξ i ∈ S) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) ∈
      empiricalWassersteinBall r S ξ ρ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine self_mem_wassersteinAmbiguityBall r S _ ρ ?_
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdirac : Measure.dirac (ξ i) Sᶜ = 0 :=
    measure_mono_null (Set.subset_compl_singleton_iff.mpr (Set.notMem_compl_iff.mpr (hξ i)))
      (by rw [Measure.dirac_apply' _ (measurableSet_singleton (ξ i)).compl]; simp)
  simp [hdirac]

/-- The empirical Wasserstein ambiguity ball is nonempty whenever `0 < n` and all sample points
lie in `S`. -/
theorem empiricalWassersteinBall_nonempty {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {n : ℕ}
    (r : ℝ≥0∞) (S : Set Ξ) (ξ : Fin n → Ξ) (ρ : ℝ) (hn : 0 < n) (hξ : ∀ i, ξ i ∈ S) :
    (empiricalWassersteinBall r S ξ ρ).Nonempty :=
  ⟨_, empiricalMeasure_mem_empiricalWassersteinBall r S ξ ρ hn hξ⟩

/-- On a Polish Borel pseudometric space, a zero-radius Wasserstein ambiguity ball of nonzero
order `r` around a probability measure concentrated on `S` collapses to the singleton `{μ₀}`. -/
theorem wassersteinAmbiguityBall_zero_eq_singleton {Ξ : Type*} [PseudoMetricSpace Ξ]
    [PolishSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] (r : ℝ≥0∞) (S : Set Ξ)
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (hr : r ≠ 0) (hμ₀ : μ₀ Sᶜ = 0) :
    wassersteinAmbiguityBall r S μ₀ 0 = {μ₀} := by
  ext P
  simp only [mem_wassersteinAmbiguityBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hP, _hS, hW⟩ ↦ TauCeti.eq_of_wassersteinEDist_eq_zero hr P μ₀ hW, ?_⟩
  intro h
  rw [h]
  exact ⟨inferInstance, hμ₀,
    TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist r μ₀⟩

/-- On a Polish Borel pseudometric space, a zero-radius empirical Wasserstein ball of nonzero
order `r` with `0 < n` and samples in `S` collapses to the singleton empirical measure. -/
theorem empiricalWassersteinBall_zero_eq_singleton {Ξ : Type*} [PseudoMetricSpace Ξ]
    [PolishSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ} (r : ℝ≥0∞) (S : Set Ξ)
    (ξ : Fin n → Ξ) (hr : r ≠ 0) (hn : 0 < n) (hξ : ∀ i, ξ i ∈ S) :
    empiricalWassersteinBall r S ξ 0 =
      {(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmem := empiricalMeasure_mem_empiricalWassersteinBall r S ξ 0 hn hξ
  rw [empiricalWassersteinBall_def]
  exact wassersteinAmbiguityBall_zero_eq_singleton r S _ hr
    (mem_empiricalWassersteinBall_iff.mp hmem).2.1

/-- Non-degenerate witness on `ℝ`: `δ_1` belongs to the radius-1 `W₁` ball around `δ_0` and
differs from `δ_0`. -/
theorem dirac_one_mem_wassersteinAmbiguityBall_dirac_zero :
    Measure.dirac (1 : ℝ) ∈ wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 1 ∧
      Measure.dirac (1 : ℝ) ≠ Measure.dirac (0 : ℝ) := by
  refine ⟨⟨inferInstance, by simp, ?_⟩, ?_⟩
  · rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  · intro h
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ {(1 : ℝ)}) h
    simp at h1

/-- Non-tautology witness on `ℝ`: `δ_2` lies outside the radius-1 `W₁` ball around `δ_0`. -/
theorem dirac_two_notMem_wassersteinAmbiguityBall_dirac_zero :
    Measure.dirac (2 : ℝ) ∉ wassersteinAmbiguityBall 1 Set.univ (Measure.dirac (0 : ℝ)) 1 := by
  intro h
  have hW := (mem_wassersteinAmbiguityBall_iff.mp h).2.2
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq] at hW
  norm_num at hW

/-- Support-sharpness witness on `ℝ`: `δ_1` lies outside the radius-1 `W₁` ball supported on
`{0}`, even though its Wasserstein distance to `δ_0` is `1`. -/
theorem dirac_one_notMem_wassersteinAmbiguityBall_singleton_zero :
    Measure.dirac (1 : ℝ) ∉ wassersteinAmbiguityBall 1 {0} (Measure.dirac (0 : ℝ)) 1 := by
  intro h
  have hS := (mem_wassersteinAmbiguityBall_iff.mp h).2.1
  have h1 : Measure.dirac (1 : ℝ) ({(0 : ℝ)}ᶜ) = 1 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
    simp
  simp_all

/-- Empirical ball witness on `ℝ` with `2` samples `![0, 1]`: `δ_0` lies inside the radius-1
empirical `W₁` ball and differs from the empirical measure. -/
theorem dirac_zero_mem_empiricalWassersteinBall_fin2 :
    Measure.dirac (0 : ℝ) ∈ empiricalWassersteinBall 1 Set.univ (![0, 1] : Fin 2 → ℝ) 1 ∧
      Measure.dirac (0 : ℝ) ≠
        (TauCeti.Probability.empiricalFiniteMeasure (![0, 1] : Fin 2 → ℝ) : Measure ℝ) := by
  refine ⟨⟨inferInstance, by simp, ?_⟩, ?_⟩
  · rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right]
    simp_rw [edist_dist, Real.dist_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro h
    have h0 : (1 : ℝ≥0∞) = 2⁻¹ := by
      have h' := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) h
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure] at h'
      simpa [Fin.sum_univ_two, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] using h'
    have hmul := congrArg (· * (2 : ℝ≥0∞)) h0
    rw [one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at hmul
    norm_num at hmul

/-- Negative empirical ball witness on `ℝ` with `2` samples `![0, 1]`: `δ_2` lies outside the
radius-1 empirical `W₁` ball. -/
theorem dirac_two_notMem_empiricalWassersteinBall_fin2 :
    Measure.dirac (2 : ℝ) ∉ empiricalWassersteinBall 1 Set.univ (![0, 1] : Fin 2 → ℝ) 1 := by
  intro h
  have hW := (mem_empiricalWassersteinBall_iff.mp h).2.2
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable] at hW
  simp_rw [eNorm_eq_self] at hW
  rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right] at hW
  simp_rw [edist_dist, Real.dist_eq] at hW
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hW
  norm_num at hW
  have hmul : (2 : ℝ≥0∞) * (2⁻¹ * 3) ≤ 2 * 1 := mul_le_mul_of_nonneg_left hW zero_le
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul
  norm_num at hmul

end WassersteinBalls

/-! ### Closed-ball worst-case robustification -/

section BallUpperBound

/-- Worst-case upper bound of `g : Ξ → ℝ` over the closed ball `Metric.closedBall ξ₀ ρ`. -/
noncomputable def ballUpperBound {Ξ : Type*} [PseudoMetricSpace Ξ] (g : Ξ → ℝ) (ξ₀ : Ξ)
    (ρ : ℝ) : ℝ :=
  sSup (g '' Metric.closedBall ξ₀ ρ)

/-- Definitional unfolding of `ballUpperBound`. -/
theorem ballUpperBound_def {Ξ : Type*} [PseudoMetricSpace Ξ] (g : Ξ → ℝ) (ξ₀ : Ξ) (ρ : ℝ) :
    ballUpperBound g ξ₀ ρ = sSup (g '' Metric.closedBall ξ₀ ρ) :=
  rfl

/-- Any point in `Metric.closedBall ξ₀ ρ` bounds `ballUpperBound g ξ₀ ρ` from below when
`g '' Metric.closedBall ξ₀ ρ` is bounded above. -/
theorem le_ballUpperBound_of_mem_closedBall {Ξ : Type*} [PseudoMetricSpace Ξ] {g : Ξ → ℝ}
    {ξ₀ ζ : Ξ} {ρ : ℝ} (hbdd : BddAbove (g '' Metric.closedBall ξ₀ ρ))
    (hζ : ζ ∈ Metric.closedBall ξ₀ ρ) :
    g ζ ≤ ballUpperBound g ξ₀ ρ :=
  le_csSup hbdd ⟨ζ, hζ, rfl⟩

/-- The center evaluation `g ξ₀` is at most `ballUpperBound g ξ₀ ρ` for `0 ≤ ρ` when `g` is
bounded above on the closed ball. -/
theorem le_ballUpperBound_self {Ξ : Type*} [PseudoMetricSpace Ξ] {g : Ξ → ℝ} {ξ₀ : Ξ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hbdd : BddAbove (g '' Metric.closedBall ξ₀ ρ)) :
    g ξ₀ ≤ ballUpperBound g ξ₀ ρ :=
  le_ballUpperBound_of_mem_closedBall hbdd (Metric.mem_closedBall_self hρ)

/-- A uniform upper bound on `Metric.closedBall ξ₀ ρ` bounds `ballUpperBound g ξ₀ ρ` when
`0 ≤ ρ`. -/
theorem ballUpperBound_le_of_forall {Ξ : Type*} [PseudoMetricSpace Ξ] {g : Ξ → ℝ} {ξ₀ : Ξ}
    {ρ s : ℝ} (hρ : 0 ≤ ρ) (h : ∀ ζ ∈ Metric.closedBall ξ₀ ρ, g ζ ≤ s) :
    ballUpperBound g ξ₀ ρ ≤ s := by
  refine csSup_le ((Metric.nonempty_closedBall.mpr hρ).image g) ?_
  rintro y ⟨ζ, hζ, rfl⟩
  exact h ζ hζ

/-- Characterization of `ballUpperBound g ξ₀ ρ ≤ s` when `0 ≤ ρ` and `g` is bounded above on
the closed ball. -/
theorem ballUpperBound_le_iff {Ξ : Type*} [PseudoMetricSpace Ξ] {g : Ξ → ℝ} {ξ₀ : Ξ} {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hbdd : BddAbove (g '' Metric.closedBall ξ₀ ρ)) :
    ballUpperBound g ξ₀ ρ ≤ s ↔ ∀ ζ ∈ Metric.closedBall ξ₀ ρ, g ζ ≤ s := by
  rw [ballUpperBound_def, csSup_le_iff hbdd ((Metric.nonempty_closedBall.mpr hρ).image g)]
  exact ⟨fun h ζ hζ ↦ h (g ζ) ⟨ζ, hζ, rfl⟩, fun h y ⟨ζ, hζ, hy⟩ ↦ hy ▸ h ζ hζ⟩

/-- Monotonicity of `ballUpperBound g ξ₀ ρ` in `ρ` for `0 ≤ ρ₁ ≤ ρ₂` when `g` is bounded above
on the larger ball. -/
theorem ballUpperBound_mono_rho {Ξ : Type*} [PseudoMetricSpace Ξ] {g : Ξ → ℝ} {ξ₀ : Ξ}
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hbdd : BddAbove (g '' Metric.closedBall ξ₀ ρ₂)) :
    ballUpperBound g ξ₀ ρ₁ ≤ ballUpperBound g ξ₀ ρ₂ :=
  csSup_le_csSup hbdd ((Metric.nonempty_closedBall.mpr hρ₁).image g)
    (Set.image_mono (Metric.closedBall_subset_closedBall hρ))

/-- On a metric space, the closed-ball worst-case upper bound at radius `0` reduces to `g ξ₀`. -/
@[simp]
theorem ballUpperBound_zero {Ξ : Type*} [MetricSpace Ξ] (g : Ξ → ℝ) (ξ₀ : Ξ) :
    ballUpperBound g ξ₀ 0 = g ξ₀ := by
  simp [ballUpperBound_def, Metric.closedBall_zero]

end BallUpperBound

/-! ### Bi-affine evaluation, Hölder upper bound, attainment, and LP reformulation -/

section BiaffineDualNorm

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq r <;> simp [h]

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain h | rfl | h := lt_trichotomy r 0
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- Bi-affine evaluation `dotProduct ζ (a x) + b x` for decision `x : X` and realization
`ζ : ι → ℝ`. -/
def biaffineEval {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ)) (b : X → ℝ) (x : X)
    (ζ : ι → ℝ) : ℝ :=
  dotProduct ζ (a x) + b x

/-- Definitional unfolding of `biaffineEval`. -/
theorem biaffineEval_def {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ)) (b : X → ℝ) (x : X) :
    biaffineEval a b x = fun ζ ↦ dotProduct ζ (a x) + b x :=
  rfl

/-- Evaluation of `biaffineEval`. -/
@[simp, grind =]
theorem biaffineEval_apply {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ)) (b : X → ℝ) (x : X)
    (ζ : ι → ℝ) :
    biaffineEval a b x ζ = dotProduct ζ (a x) + b x :=
  rfl

/-- Bi-affine `q`-dual-norm upper bound `ρ * ‖WithLp.toLp q (a x)‖ + dotProduct ξ (a x) + b x`. -/
noncomputable def biaffineDualUpper {X ι : Type*} [Fintype ι] (q : ℝ≥0∞)
    (a : X → (ι → ℝ)) (b : X → ℝ) (ρ : ℝ) (x : X) (ξ : ι → ℝ) : ℝ :=
  ρ * ‖WithLp.toLp q (a x)‖ + dotProduct ξ (a x) + b x

/-- Definitional unfolding of `biaffineDualUpper`. -/
theorem biaffineDualUpper_def {X ι : Type*} [Fintype ι] (q : ℝ≥0∞) (a : X → (ι → ℝ))
    (b : X → ℝ) (ρ : ℝ) (x : X) :
    biaffineDualUpper q a b ρ x = fun ξ ↦ ρ * ‖WithLp.toLp q (a x)‖ + dotProduct ξ (a x) + b x :=
  rfl

/-- Evaluation of `biaffineDualUpper`. -/
@[simp, grind =]
theorem biaffineDualUpper_apply {X ι : Type*} [Fintype ι] (q : ℝ≥0∞) (a : X → (ι → ℝ))
    (b : X → ℝ) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    biaffineDualUpper q a b ρ x ξ = ρ * ‖WithLp.toLp q (a x)‖ + dotProduct ξ (a x) + b x :=
  rfl

/-- Finite-dimensional Hölder inequality for `dotProduct` against `PiLp` norms across all
conjugate exponent pairs `[p.HolderConjugate q]` (including `p = 1, ∞` and `1 < p < ∞`). -/
theorem abs_dotProduct_le_piLp_norm_mul {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (u v : ι → ℝ) :
    |dotProduct u v| ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    calc ∑ i, |u i| * |v i|
        ≤ ∑ i, |u i| * ‖WithLp.toLp ⊤ v‖ := by
          gcongr with i
          exact PiLp.norm_apply_le (WithLp.toLp ⊤ v) i
      _ = ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp ⊤ v‖ := by
          rw [← Finset.sum_mul, PiLp.norm_eq_of_L1]
          simp [Real.norm_eq_abs]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    calc ∑ i, |u i| * |v i|
        ≤ ∑ i, ‖WithLp.toLp ⊤ u‖ * |v i| := by
          gcongr with i
          exact PiLp.norm_apply_le (WithLp.toLp ⊤ u) i
      _ = ‖WithLp.toLp ⊤ u‖ * ‖WithLp.toLp 1 v‖ := by
          rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]
          simp [Real.norm_eq_abs]
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
  have hpqR : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpqR
    (fun i _ ↦ abs_nonneg (u i)) (fun i _ ↦ abs_nonneg (v i))).trans_eq ?_
  rw [PiLp.norm_eq_sum hpqR.pos, PiLp.norm_eq_sum hpqR.symm.pos]
  simp [Real.norm_eq_abs]

/-- General Hölder upper bound for `biaffineEval` over a `PiLp` closed ball of radius `ρ`. -/
theorem biaffineEval_le_biaffineDualUpper {X ι : Type*} [Fintype ι] {p q : ℝ≥0∞}
    [p.HolderConjugate q] {a : X → (ι → ℝ)} {b : X → ℝ} {ρ : ℝ} {x : X} {ξ ζ : ι → ℝ}
    (hζ : ‖WithLp.toLp p (ζ - ξ)‖ ≤ ρ) :
    biaffineEval a b x ζ ≤ biaffineDualUpper q a b ρ x ξ := by
  have hsplit : dotProduct ζ (a x) = dotProduct (ζ - ξ) (a x) + dotProduct ξ (a x) := by
    rw [← add_dotProduct, sub_add_cancel]
  have hdot : dotProduct (ζ - ξ) (a x) ≤ ρ * ‖WithLp.toLp q (a x)‖ :=
    (le_abs_self _).trans <|
      (abs_dotProduct_le_piLp_norm_mul p q (ζ - ξ) (a x)).trans <|
        mul_le_mul_of_nonneg_right hζ (PiLp.norm_nonneg' _)
  rw [biaffineEval_apply, biaffineDualUpper_apply, hsplit]
  linarith

/-- At radius `0`, `biaffineDualUpper` collapses to `biaffineEval`. -/
theorem biaffineDualUpper_zero {X ι : Type*} [Fintype ι] (q : ℝ≥0∞) (a : X → (ι → ℝ))
    (b : X → ℝ) (x : X) (ξ : ι → ℝ) :
    biaffineDualUpper q a b 0 x ξ = biaffineEval a b x ξ := by
  simp [biaffineDualUpper_apply, biaffineEval_apply]

/-- Monotonicity of `biaffineDualUpper` in the radius `ρ` for every exponent `q : ℝ≥0∞`. -/
theorem biaffineDualUpper_mono_rho {X ι : Type*} [Fintype ι] (q : ℝ≥0∞) (a : X → (ι → ℝ))
    (b : X → ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (x : X) (ξ : ι → ℝ) :
    biaffineDualUpper q a b ρ₁ x ξ ≤ biaffineDualUpper q a b ρ₂ x ξ := by
  rw [biaffineDualUpper_apply, biaffineDualUpper_apply]
  have hmul : ρ₁ * ‖WithLp.toLp q (a x)‖ ≤ ρ₂ * ‖WithLp.toLp q (a x)‖ :=
    mul_le_mul_of_nonneg_right hρ (PiLp.norm_nonneg' _)
  linarith

/-- Center evaluation is bounded above by `biaffineDualUpper` whenever `0 ≤ ρ`. -/
theorem biaffineEval_le_biaffineDualUpper_self {X ι : Type*} [Fintype ι] (q : ℝ≥0∞)
    (a : X → (ι → ℝ)) (b : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    biaffineEval a b x ξ ≤ biaffineDualUpper q a b ρ x ξ := by
  rw [← biaffineDualUpper_zero q a b x ξ]
  exact biaffineDualUpper_mono_rho q a b hρ x ξ

/-- Worst-case `ℓ₁`-ball perturbation of `ξ`: shifts a coordinate maximizing `|a x k|` by
`ρ * Real.sign (a x k₀)` when `Nonempty ι`, and equals `ξ` when `ι` is empty. -/
noncomputable def worstCasePerturbationL1 {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (ρ : ℝ) (x : X) (ξ : ι → ℝ) : ι → ℝ := by
  classical
  exact if h : Nonempty ι then
    let k₀ := Classical.choose (Finset.univ.exists_max_image (fun k ↦ |a x k|)
      (Finset.univ_nonempty_iff.mpr h))
    fun k ↦ if k = k₀ then ξ k + ρ * Real.sign (a x k₀) else ξ k
  else ξ

/-- Definitional unfolding of `worstCasePerturbationL1`. -/
theorem worstCasePerturbationL1_def {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ)) (ρ : ℝ)
    (x : X) (ξ : ι → ℝ) :
    worstCasePerturbationL1 a ρ x ξ = by
      classical
      exact if h : Nonempty ι then
        let k₀ := Classical.choose (Finset.univ.exists_max_image (fun k ↦ |a x k|)
          (Finset.univ_nonempty_iff.mpr h))
        fun k ↦ if k = k₀ then ξ k + ρ * Real.sign (a x k₀) else ξ k
      else ξ :=
  rfl

/-- Over an empty index type, `worstCasePerturbationL1` reduces to `ξ`. -/
@[simp]
theorem worstCasePerturbationL1_of_isEmpty {X ι : Type*} [Fintype ι] [IsEmpty ι]
    (a : X → (ι → ℝ)) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    worstCasePerturbationL1 a ρ x ξ = ξ := by
  ext k
  exact isEmptyElim k

private lemma exists_worstCasePerturbationL1_index {X ι : Type*} [Fintype ι]
    (hι : Nonempty ι) (a : X → (ι → ℝ)) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    ∃ k₀ : ι, (∀ k : ι, |a x k| ≤ |a x k₀|) ∧
      worstCasePerturbationL1 a ρ x ξ k₀ = ξ k₀ + ρ * Real.sign (a x k₀) ∧
      ∀ k : ι, k ≠ k₀ → worstCasePerturbationL1 a ρ x ξ k = ξ k := by
  classical
  refine ⟨Classical.choose (Finset.univ.exists_max_image (fun k ↦ |a x k|)
    (Finset.univ_nonempty_iff.mpr hι)), ?_, ?_, fun k hk ↦ ?_⟩
  · exact fun k ↦ (Classical.choose_spec (Finset.univ.exists_max_image (fun k ↦ |a x k|)
      (Finset.univ_nonempty_iff.mpr hι))).2 k (Finset.mem_univ k)
  · simp only [worstCasePerturbationL1_def, hι, ↓reduceDIte, ↓reduceIte]
  · simp only [worstCasePerturbationL1_def, hι, ↓reduceDIte]
    exact ite_eq_right_iff.mpr fun h ↦ (hk h).elim

/-- The `ℓ₁` distance from `worstCasePerturbationL1 a ρ x ξ` to `ξ` is at most `ρ` when
`0 ≤ ρ`. -/
theorem dist_toLp_one_worstCasePerturbationL1_le {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    dist (WithLp.toLp 1 (worstCasePerturbationL1 a ρ x ξ)) (WithLp.toLp 1 ξ) ≤ ρ := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hι : Nonempty ι
  · obtain ⟨k₀, _hmax, hval_eq, hval_ne⟩ := exists_worstCasePerturbationL1_index hι a ρ x ξ
    rw [Finset.sum_eq_single k₀]
    · rw [hval_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sign_le_one (a x k₀)) hρ
    · intro k _hk hk_ne
      simp [hval_ne k hk_ne]
    · intro hk₀
      exact (hk₀ (Finset.mem_univ k₀)).elim
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp [hρ]

/-- Norm-of-difference form of `dist_toLp_one_worstCasePerturbationL1_le`. -/
theorem norm_toLp_one_worstCasePerturbationL1_sub_le {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    ‖WithLp.toLp 1 (worstCasePerturbationL1 a ρ x ξ - ξ)‖ ≤ ρ := by
  simpa [dist_eq_norm, ← WithLp.toLp_sub] using
    dist_toLp_one_worstCasePerturbationL1_le a hρ x ξ

/-- `worstCasePerturbationL1` attains `biaffineDualUpper ⊤ a b ρ x ξ`. -/
theorem biaffineEval_worstCasePerturbationL1 {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    biaffineEval a b x (worstCasePerturbationL1 a ρ x ξ) = biaffineDualUpper ⊤ a b ρ x ξ := by
  rw [biaffineEval_apply, biaffineDualUpper_apply]
  by_cases hι : Nonempty ι
  · obtain ⟨k₀, hmax, hval_eq, hval_ne⟩ := exists_worstCasePerturbationL1_index hι a ρ x ξ
    have htop : ‖WithLp.toLp ⊤ (a x)‖ = |a x k₀| := by
      simp only [PiLp.norm_eq_ciSup, Real.norm_eq_abs]
      exact le_antisymm (ciSup_le hmax)
        (le_ciSup (Finite.bddAbove_range (fun k ↦ |a x k|)) k₀)
    have hsplit : dotProduct (worstCasePerturbationL1 a ρ x ξ) (a x) =
        dotProduct (worstCasePerturbationL1 a ρ x ξ - ξ) (a x) + dotProduct ξ (a x) := by
      rw [← add_dotProduct, sub_add_cancel]
    have hsum : dotProduct (worstCasePerturbationL1 a ρ x ξ - ξ) (a x) = ρ * |a x k₀| := by
      rw [dotProduct, Finset.sum_eq_single k₀]
      · simp [hval_eq, mul_assoc, sign_mul_self]
      · intro k _hk hk_ne
        simp [hval_ne k hk_ne]
      · intro hk₀
        exact (hk₀ (Finset.mem_univ k₀)).elim
    rw [hsplit, hsum, htop]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp [dotProduct, PiLp.norm_eq_ciSup]

/-- `biaffineDualUpper ⊤ a b ρ x ξ` is the exact maximum of `biaffineEval a b x` over the `ℓ₁`
closed ball of radius `ρ` around `ξ` whenever `0 ≤ ρ`. -/
theorem isGreatest_biaffineEval_over_l1Ball {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    IsGreatest (biaffineEval a b x '' {ζ : ι → ℝ | ‖WithLp.toLp 1 (ζ - ξ)‖ ≤ ρ})
      (biaffineDualUpper ⊤ a b ρ x ξ) := by
  refine ⟨⟨worstCasePerturbationL1 a ρ x ξ,
    norm_toLp_one_worstCasePerturbationL1_sub_le a hρ x ξ,
    biaffineEval_worstCasePerturbationL1 a b ρ x ξ⟩, ?_⟩
  rintro y ⟨ζ, hζ, rfl⟩
  exact biaffineEval_le_biaffineDualUpper hζ

private lemma image_biaffineEval_closedBall {X ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : X → (ι → ℝ)) (b : X → ℝ) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    (fun ζ : PiLp p (fun _ : ι ↦ ℝ) ↦ biaffineEval a b x (WithLp.ofLp ζ)) ''
        Metric.closedBall (WithLp.toLp p ξ) ρ =
      biaffineEval a b x '' {ζ : ι → ℝ | ‖WithLp.toLp p (ζ - ξ)‖ ≤ ρ} := by
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨WithLp.ofLp ζ, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, WithLp.toLp_sub] using hζ
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨WithLp.toLp p ζ, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub] using hζ

/-- Closed-ball upper bound of `biaffineEval a b x` over the `PiLp 1` closed ball of radius `ρ`
around `WithLp.toLp 1 ξ` equals `biaffineDualUpper ⊤ a b ρ x ξ` for `0 ≤ ρ`. -/
theorem ballUpperBound_biaffineEval_l1_eq_top {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    ballUpperBound (fun ζ : PiLp 1 (fun _ : ι ↦ ℝ) ↦ biaffineEval a b x (WithLp.ofLp ζ))
      (WithLp.toLp 1 ξ) ρ = biaffineDualUpper ⊤ a b ρ x ξ := by
  rw [ballUpperBound_def, image_biaffineEval_closedBall]
  exact (isGreatest_biaffineEval_over_l1Ball a b hρ x ξ).csSup_eq

/-- Worst-case `ℓ∞`-ball perturbation of `ξ`: shifts every coordinate `k` by
`ρ * Real.sign (a x k)`. -/
noncomputable def worstCasePerturbationLInf {X ι : Type*} (a : X → (ι → ℝ)) (ρ : ℝ) (x : X)
    (ξ : ι → ℝ) : ι → ℝ :=
  fun k ↦ ξ k + ρ * Real.sign (a x k)

/-- Definitional unfolding of `worstCasePerturbationLInf`. -/
theorem worstCasePerturbationLInf_def {X ι : Type*} (a : X → (ι → ℝ)) (ρ : ℝ) (x : X)
    (ξ : ι → ℝ) :
    worstCasePerturbationLInf a ρ x ξ = fun k ↦ ξ k + ρ * Real.sign (a x k) :=
  rfl

/-- Coordinatewise evaluation of `worstCasePerturbationLInf`. -/
@[simp, grind =]
theorem worstCasePerturbationLInf_apply {X ι : Type*} (a : X → (ι → ℝ)) (ρ : ℝ) (x : X)
    (ξ : ι → ℝ) (k : ι) :
    worstCasePerturbationLInf a ρ x ξ k = ξ k + ρ * Real.sign (a x k) :=
  rfl

/-- The `ℓ∞` distance from `worstCasePerturbationLInf a ρ x ξ` to `ξ` is at most `ρ` when
`0 ≤ ρ`. -/
theorem dist_toLp_top_worstCasePerturbationLInf_le {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    dist (WithLp.toLp ∞ (worstCasePerturbationLInf a ρ x ξ)) (WithLp.toLp ∞ ξ) ≤ ρ := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hρ]
  intro k
  simp only [Pi.sub_apply, worstCasePerturbationLInf_apply, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sign_le_one (a x k)) hρ

/-- Norm-of-difference form of `dist_toLp_top_worstCasePerturbationLInf_le`. -/
theorem norm_toLp_top_worstCasePerturbationLInf_sub_le {X ι : Type*} [Fintype ι]
    (a : X → (ι → ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    ‖WithLp.toLp ∞ (worstCasePerturbationLInf a ρ x ξ - ξ)‖ ≤ ρ := by
  simpa [dist_eq_norm, ← WithLp.toLp_sub] using
    dist_toLp_top_worstCasePerturbationLInf_le a hρ x ξ

/-- `worstCasePerturbationLInf` attains `biaffineDualUpper 1 a b ρ x ξ`. -/
theorem biaffineEval_worstCasePerturbationLInf {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) (ρ : ℝ) (x : X) (ξ : ι → ℝ) :
    biaffineEval a b x (worstCasePerturbationLInf a ρ x ξ) = biaffineDualUpper 1 a b ρ x ξ := by
  rw [biaffineEval_apply, biaffineDualUpper_apply, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs, dotProduct, worstCasePerturbationLInf_apply, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hsum : ∑ k : ι, ρ * Real.sign (a x k) * a x k = ∑ k : ι, ρ * |a x k| :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, sign_mul_self]
  linarith [hsum]

/-- `biaffineDualUpper 1 a b ρ x ξ` is the exact maximum of `biaffineEval a b x` over the `ℓ∞`
closed ball of radius `ρ` around `ξ` whenever `0 ≤ ρ`. -/
theorem isGreatest_biaffineEval_over_lInfBall {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    IsGreatest (biaffineEval a b x '' {ζ : ι → ℝ | ‖WithLp.toLp ∞ (ζ - ξ)‖ ≤ ρ})
      (biaffineDualUpper 1 a b ρ x ξ) := by
  refine ⟨⟨worstCasePerturbationLInf a ρ x ξ,
    norm_toLp_top_worstCasePerturbationLInf_sub_le a hρ x ξ,
    biaffineEval_worstCasePerturbationLInf a b ρ x ξ⟩, ?_⟩
  rintro y ⟨ζ, hζ, rfl⟩
  exact biaffineEval_le_biaffineDualUpper hζ

/-- Closed-ball upper bound of `biaffineEval a b x` over the `PiLp ∞` closed ball of radius `ρ`
around `WithLp.toLp ∞ ξ` equals `biaffineDualUpper 1 a b ρ x ξ` for `0 ≤ ρ`. -/
theorem ballUpperBound_biaffineEval_lInf_eq_one {X ι : Type*} [Fintype ι] (a : X → (ι → ℝ))
    (b : X → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) :
    ballUpperBound (fun ζ : PiLp ∞ (fun _ : ι ↦ ℝ) ↦ biaffineEval a b x (WithLp.ofLp ζ))
      (WithLp.toLp ∞ ξ) ρ = biaffineDualUpper 1 a b ρ x ξ := by
  rw [ballUpperBound_def, image_biaffineEval_closedBall]
  exact (isGreatest_biaffineEval_over_lInfBall a b hρ x ξ).csSup_eq

/-- Linear epigraph reformulation of `biaffineDualUpper ⊤ a b ρ x ξ ≤ s` via the auxiliary
variable `v ≥ ‖WithLp.toLp ⊤ (a x)‖`, for `0 ≤ ρ`. -/
theorem biaffineDualUpper_top_le_iff_exists {X ι : Type*} [Fintype ι]
    {a : X → (ι → ℝ)} {b : X → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) (s : ℝ) :
    biaffineDualUpper ⊤ a b ρ x ξ ≤ s ↔
      ∃ v : ℝ, 0 ≤ v ∧ ‖WithLp.toLp ⊤ (a x)‖ ≤ v ∧ ρ * v + dotProduct ξ (a x) + b x ≤ s := by
  refine ⟨fun h ↦ ⟨‖WithLp.toLp ⊤ (a x)‖, norm_nonneg _, le_rfl, ?_⟩, ?_⟩
  · simpa [biaffineDualUpper_apply] using h
  · rintro ⟨v, _hv0, hv, hs⟩
    rw [biaffineDualUpper_apply]
    nlinarith [mul_le_mul_of_nonneg_left hv hρ]

/-- Coordinatewise linear programming reformulation of `biaffineDualUpper ⊤ a b ρ x ξ ≤ s` via
an auxiliary scalar `v ≥ 0` bounding `|a x k|` for all `k : ι`, for `0 ≤ ρ`. -/
theorem biaffineDualUpper_top_le_iff_exists_forall_abs_le {X ι : Type*} [Fintype ι]
    {a : X → (ι → ℝ)} {b : X → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : X) (ξ : ι → ℝ) (s : ℝ) :
    biaffineDualUpper ⊤ a b ρ x ξ ≤ s ↔
      ∃ v : ℝ, 0 ≤ v ∧ (∀ k, |a x k| ≤ v) ∧ ρ * v + dotProduct ξ (a x) + b x ≤ s := by
  rw [biaffineDualUpper_top_le_iff_exists hρ]
  constructor
  · rintro ⟨v, hv0, hv, hs⟩
    refine ⟨v, hv0, ?_, hs⟩
    rwa [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hv0] at hv
  · rintro ⟨v, hv0, hv, hs⟩
    refine ⟨v, hv0, ?_, hs⟩
    rwa [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hv0]

/-- Non-degenerate witness on `Fin 2 → ℝ` with nontrivial decision carrier `ℝ`: for
`a x = ![x, -2 * x]`, `b x = x`, `x = 1`, `ξ = ![1, 0]`, and radius `ρ = 2`, the `ℓ∞` dual-norm
upper bound equals `6` and satisfies the linear epigraph inequality `≤ 6` with an active `ℓ₁`-ball
maximizer. -/
theorem biaffineDualUpper_fin2_witness_le :
    let a : ℝ → (Fin 2 → ℝ) := fun x ↦ ![x, -2 * x]
    let b : ℝ → ℝ := fun x ↦ x
    let ξ : Fin 2 → ℝ := ![1, 0]
    biaffineDualUpper ⊤ a b 2 (1 : ℝ) ξ ≤ 6 ∧
      ∃ ζ : Fin 2 → ℝ, ‖WithLp.toLp 1 (ζ - ξ)‖ ≤ 2 ∧ biaffineEval a b (1 : ℝ) ζ = 6 := by
  intro a b ξ
  have hnorm : ‖WithLp.toLp ⊤ (a (1 : ℝ))‖ = 2 := by
    rw [PiLp.norm_toLp, Pi.norm_def]
    simp [a, Fin.univ_succ]
  have hval : biaffineDualUpper ⊤ a b 2 (1 : ℝ) ξ = 6 := by
    rw [biaffineDualUpper_apply, hnorm]
    simp [dotProduct, a, b, ξ, Fin.sum_univ_two]
    norm_num
  refine ⟨hval.le, worstCasePerturbationL1 a 2 (1 : ℝ) ξ,
    norm_toLp_one_worstCasePerturbationL1_sub_le a (by norm_num) (1 : ℝ) ξ, ?_⟩
  rw [biaffineEval_worstCasePerturbationL1, hval]

/-- Non-tautology witness on `Fin 2 → ℝ` with nontrivial decision carrier `ℝ`: the same `ℓ₁`-ball
worst-case problem strictly exceeds `5`, failing the linear epigraph bound at `s = 5`. -/
theorem not_biaffineDualUpper_fin2_witness_lt :
    let a : ℝ → (Fin 2 → ℝ) := fun x ↦ ![x, -2 * x]
    let b : ℝ → ℝ := fun x ↦ x
    let ξ : Fin 2 → ℝ := ![1, 0]
    ¬ biaffineDualUpper ⊤ a b 2 (1 : ℝ) ξ ≤ 5 := by
  intro a b ξ hle
  obtain ⟨ζ, hζ, hval⟩ := biaffineDualUpper_fin2_witness_le.2
  have hle' : biaffineEval a b (1 : ℝ) ζ ≤ 5 :=
    (biaffineEval_le_biaffineDualUpper hζ).trans hle
  linarith

end BiaffineDualNorm

end ChanceConstrained
