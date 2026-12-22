module

public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Halmos Metric, Aperiodicity, and Rokhlin Towers on Measure-Algebra Automorphisms

This module develops the Halmos metric `MeasureTheory.MeasureAlgebraAut.halmosDist` on the
automorphism group `MeasureTheory.MeasureAlgebraAut μ` of a finite measure space, its metrization
and sequential completeness for the weak topology, Boolean aperiodicity
(`MeasureTheory.MeasureAlgebraAut.IsAperiodic`), point-realization equivalence, and Rokhlin's
lemma for both arbitrary point realizations and abstract measure-algebra automorphisms.

## Main declarations

- `MeasureTheory.MeasureAlgebraAut.halmosDist`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_def`,
  `MeasureTheory.MeasureAlgebraAut.summable_halmosDist_term`: the Halmos distance along a sequence
  in `MeasureTheory.MeasureAlgebra μ` and its termwise summability.
- `MeasureTheory.MeasureAlgebraAut.halmosDist_nonneg`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_self`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_comm`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_inv`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_triangle`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_le_four_mul`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_le_four`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_term_le`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_eq_zero_iff`,
  `MeasureTheory.MeasureAlgebraAut.halmosDist_pos_iff`: metric axioms, global diameter bounds,
  inversion invariance, and non-degeneracy on dense sequences.
- `MeasureTheory.MeasureAlgebraAut.tendsto_iff_tendsto_halmosDist`,
  `MeasureTheory.MeasureAlgebraAut.continuous_halmosDist`,
  `MeasureTheory.MeasureAlgebraAut.mem_nhds_iff_halmosDist`,
  `MeasureTheory.MeasureAlgebraAut.isOpen_iff_halmosDist`,
  `MeasureTheory.MeasureAlgebraAut.cauchySeq_tendsto_of_halmosDist`: metrization of the weak
  topology on `MeasureTheory.MeasureAlgebraAut μ` and sequential completeness.
- `MeasureTheory.MeasureAlgebraAut.IsAperiodic`,
  `MeasureTheory.MeasureAlgebraAut.isAperiodic_def`,
  `MeasureTheory.MeasureAlgebraAut.isAperiodic_iff`,
  `MeasureTheory.MeasureAlgebraAut.IsAperiodic.inv`,
  `MeasureTheory.MeasureAlgebraAut.not_isAperiodic_one`,
  `MeasureTheory.MeasureAlgebraAut.isAperiodic_ofMeasurePreserving_iff`,
  `MeasureTheory.MeasureAlgebraAut.IsAperiodic.of_realization`,
  `MeasureTheory.MeasureAlgebraAut.IsAperiodic.to_realization`: Boolean aperiodicity and its
  equivalence with point-transformation aperiodicity on standard probability spaces.
- `MeasureTheory.MeasureAlgebraAut.IsAperiodic.exists_rokhlin_tower_of_realization`,
  `MeasureTheory.MeasureAlgebraAut.IsAperiodic.exists_rokhlin_tower_measureAlgebra`: Rokhlin's
  lemma for arbitrary point realizations and for abstract measure-algebra automorphisms.
- `MeasureTheory.MeasureAlgebraAut.exists_nontrivial_aperiodic_halmosDist_witnesses`: `[Nontrivial]`
  witness on `(UnitAddCircle, AddCircle.haarAddCircle)` separating irrational rotation by `√2`
  from the identity automorphism.

## References

* D. K. Kozyreva, V. V. Ryzhikov, *Generic extensions are recurrent for aperiodic probability
  automorphisms*, arXiv:2510.16006 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory.MeasureAlgebraAut

/-! ### 1. The Halmos Metric and Weak Topology -/

section HalmosMetric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Halmos distance between two measure-algebra automorphisms `Φ` and `Ψ` with respect to a
sequence `a : ℕ → MeasureAlgebra μ`:
`∑' i : ℕ, (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i)))`. -/
noncomputable def halmosDist [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i)))

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.halmosDist`. -/
theorem halmosDist_def [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    halmosDist a Φ Ψ =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ i *
        (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))) :=
  rfl

private lemma dist_le_measure_univ_toReal [IsFiniteMeasure μ] (x y : MeasureAlgebra μ) :
    dist x y ≤ (μ Set.univ).toReal := by
  rw [MeasureAlgebra.dist_eq]
  refine ENNReal.toReal_mono (measure_ne_top μ Set.univ) ?_
  calc
    (x ∆ y).measure ≤ (⊤ : MeasureAlgebra μ).measure := MeasureAlgebra.measure_mono le_top
    _ = μ Set.univ := MeasureAlgebra.measure_top

private lemma halmosDist_term_nonneg [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))) :=
  mul_nonneg (by positivity) (add_nonneg dist_nonneg dist_nonneg)

private lemma halmosDist_term_le_bound [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))) ≤
      (1 / 2 : ℝ) ^ i * (2 * (μ Set.univ).toReal) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [dist_le_measure_univ_toReal (Φ (a i)) (Ψ (a i)),
    dist_le_measure_univ_toReal (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))]

/-- The defining series for `MeasureTheory.MeasureAlgebraAut.halmosDist` is summable for any
finite measure `μ` and any sequence `a : ℕ → MeasureAlgebra μ`. -/
theorem summable_halmosDist_term [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    Summable (fun i : ℕ ↦
      (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i)))) := by
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (2 * (μ Set.univ).toReal)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  exact Summable.of_nonneg_of_le (halmosDist_term_nonneg a Φ Ψ)
    (halmosDist_term_le_bound a Φ Ψ) hgeom

/-- Nonnegativity of the Halmos distance `halmosDist a Φ Ψ`. -/
theorem halmosDist_nonneg [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    0 ≤ halmosDist a Φ Ψ :=
  tsum_nonneg (halmosDist_term_nonneg a Φ Ψ)

/-- The Halmos distance from any automorphism to itself vanishes. -/
@[simp, grind =]
theorem halmosDist_self [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ : MeasureAlgebraAut μ) :
    halmosDist a Φ Φ = 0 := by
  simp [halmosDist_def]

/-- Symmetry of the Halmos distance `halmosDist a Φ Ψ = halmosDist a Ψ Φ`. -/
theorem halmosDist_comm [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    halmosDist a Φ Ψ = halmosDist a Ψ Φ := by
  simp only [halmosDist_def, dist_comm]

/-- Inversion invariance of the Halmos distance `halmosDist a Φ⁻¹ Ψ⁻¹ = halmosDist a Φ Ψ`. -/
@[simp, grind =]
theorem halmosDist_inv [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    halmosDist a Φ⁻¹ Ψ⁻¹ = halmosDist a Φ Ψ := by
  simp only [halmosDist_def, inv_inv, add_comm]

/-- Triangle inequality for the Halmos distance. -/
theorem halmosDist_triangle [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ Θ : MeasureAlgebraAut μ) :
    halmosDist a Φ Θ ≤ halmosDist a Φ Ψ + halmosDist a Ψ Θ := by
  rw [halmosDist_def, halmosDist_def, halmosDist_def,
    ← (summable_halmosDist_term a Φ Ψ).tsum_add (summable_halmosDist_term a Ψ Θ)]
  refine (summable_halmosDist_term a Φ Θ).tsum_le_tsum (fun i ↦ ?_)
    ((summable_halmosDist_term a Φ Ψ).add (summable_halmosDist_term a Ψ Θ))
  have h1 : dist (Φ (a i)) (Θ (a i)) ≤ dist (Φ (a i)) (Ψ (a i)) + dist (Ψ (a i)) (Θ (a i)) :=
    dist_triangle _ _ _
  have h2 : dist (Φ⁻¹ (a i)) (Θ⁻¹ (a i)) ≤
      dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i)) + dist (Ψ⁻¹ (a i)) (Θ⁻¹ (a i)) :=
    dist_triangle _ _ _
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) i]

/-- Global diameter bound for a finite measure: `halmosDist a Φ Ψ ≤ 4 * (μ Set.univ).toReal`. -/
theorem halmosDist_le_four_mul [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    halmosDist a Φ Ψ ≤ 4 * (μ Set.univ).toReal := by
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (2 * (μ Set.univ).toReal)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  calc
    halmosDist a Φ Ψ
      ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (2 * (μ Set.univ).toReal) :=
          (summable_halmosDist_term a Φ Ψ).tsum_le_tsum (halmosDist_term_le_bound a Φ Ψ) hgeom
    _ = (∑' i : ℕ, (1 / 2 : ℝ) ^ i) * (2 * (μ Set.univ).toReal) := tsum_mul_right
    _ = (1 - (1 / 2 : ℝ))⁻¹ * (2 * (μ Set.univ).toReal) := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 4 * (μ Set.univ).toReal := by ring

/-- Global diameter bound for a probability measure: `halmosDist a Φ Ψ ≤ 4`. -/
theorem halmosDist_le_four [IsProbabilityMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    halmosDist a Φ Ψ ≤ 4 := by
  simpa using halmosDist_le_four_mul a Φ Ψ

/-- Each individual series term is bounded above by `halmosDist a Φ Ψ`. -/
theorem halmosDist_term_le [IsFiniteMeasure μ] (a : ℕ → MeasureAlgebra μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))) ≤
      halmosDist a Φ Ψ :=
  (summable_halmosDist_term a Φ Ψ).le_tsum i fun k _ ↦ halmosDist_term_nonneg a Φ Ψ k

private lemma dist_apply_le_two_pow_mul_halmosDist [IsFiniteMeasure μ]
    (a : ℕ → MeasureAlgebra μ) (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    dist (Φ (a i)) (Ψ (a i)) ≤ (2 : ℝ) ^ i * halmosDist a Φ Ψ := by
  have hterm : (1 / 2 : ℝ) ^ i * dist (Φ (a i)) (Ψ (a i)) ≤ halmosDist a Φ Ψ := by
    calc
      (1 / 2 : ℝ) ^ i * dist (Φ (a i)) (Ψ (a i))
        ≤ (1 / 2 : ℝ) ^ i * (dist (Φ (a i)) (Ψ (a i)) + dist (Φ⁻¹ (a i)) (Ψ⁻¹ (a i))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (by positivity)
      _ ≤ halmosDist a Φ Ψ := halmosDist_term_le a Φ Ψ i
  have hpow : (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * dist (Φ (a i)) (Ψ (a i))) =
      dist (Φ (a i)) (Ψ (a i)) := by
    rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, one_mul]
  calc
    dist (Φ (a i)) (Ψ (a i))
      = (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * dist (Φ (a i)) (Ψ (a i))) := hpow.symm
    _ ≤ (2 : ℝ) ^ i * halmosDist a Φ Ψ := mul_le_mul_of_nonneg_left hterm (by positivity)

/-- Non-degeneracy on dense sequences: when `DenseRange a`, `halmosDist a Φ Ψ = 0 ↔ Φ = Ψ`. -/
theorem halmosDist_eq_zero_iff [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    {Φ Ψ : MeasureAlgebraAut μ} (ha : DenseRange a) :
    halmosDist a Φ Ψ = 0 ↔ Φ = Ψ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ halmosDist_self a Φ⟩
  ext x
  exact congrFun
    (ha.equalizer Φ.isometry.continuous Ψ.isometry.continuous (funext fun i ↦ by
      have hle := dist_apply_le_two_pow_mul_halmosDist a Φ Ψ i
      rw [h0, mul_zero] at hle
      exact dist_eq_zero.mp (le_antisymm hle dist_nonneg))) x

/-- Positivity characterization on dense sequences: when `DenseRange a`,
`0 < halmosDist a Φ Ψ ↔ Φ ≠ Ψ`. -/
theorem halmosDist_pos_iff [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    {Φ Ψ : MeasureAlgebraAut μ} (ha : DenseRange a) :
    0 < halmosDist a Φ Ψ ↔ Φ ≠ Ψ := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, halmosDist_eq_zero_iff ha]
  exact and_iff_right (halmosDist_nonneg a Φ Ψ)

/-- Convergence characterization in the weak topology: for `DenseRange a`, `f` converges to `Φ`
along `l` iff `halmosDist a (f x) Φ` converges to `0`. -/
theorem tendsto_iff_tendsto_halmosDist {X : Type*} [IsFiniteMeasure μ] {l : Filter X}
    {f : X → MeasureAlgebraAut μ} {a : ℕ → MeasureAlgebra μ} {Φ : MeasureAlgebraAut μ}
    (ha : DenseRange a) :
    Tendsto f l (𝓝 Φ) ↔ Tendsto (fun x ↦ halmosDist a (f x) Φ) l (𝓝 0) := by
  refine ⟨fun hf ↦ ?_, fun hdist ↦ ?_⟩
  · have hcont : Continuous (fun Ψ : MeasureAlgebraAut μ ↦ halmosDist a Ψ Φ) := by
      refine continuous_tsum (fun i ↦ ?_)
        ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_right
          (2 * (μ Set.univ).toReal))
        (fun i Ψ ↦ ?_)
      · exact continuous_const.mul
          (((continuous_eval (a i)).dist continuous_const).add
            (((continuous_eval (a i)).comp continuous_inv).dist continuous_const))
      · rw [Real.norm_of_nonneg (halmosDist_term_nonneg a Ψ Φ i)]
        exact halmosDist_term_le_bound a Ψ Φ i
    have htend : Tendsto (fun x ↦ halmosDist a (f x) Φ) l (𝓝 (halmosDist a Φ Φ)) :=
      (hcont.tendsto Φ).comp hf
    rwa [halmosDist_self] at htend
  · rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]
    intro b
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (ha.closure_eq ▸ mem_univ b)
      (ε / 3) (by positivity)
    have hi' : dist (a i) b < ε / 3 := by rwa [dist_comm]
    have hδ : 0 < (1 / 2 : ℝ) ^ i * (ε / 3) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hdist ((1 / 2 : ℝ) ^ i * (ε / 3)) hδ] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (halmosDist_nonneg a (f x) Φ)] at hx
    have hterm : (1 / 2 : ℝ) ^ i * dist (f x (a i)) (Φ (a i)) < (1 / 2 : ℝ) ^ i * (ε / 3) := by
      calc
        (1 / 2 : ℝ) ^ i * dist (f x (a i)) (Φ (a i))
          ≤ (1 / 2 : ℝ) ^ i *
              (dist (f x (a i)) (Φ (a i)) + dist ((f x)⁻¹ (a i)) (Φ⁻¹ (a i))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (by positivity)
        _ ≤ halmosDist a (f x) Φ := halmosDist_term_le a (f x) Φ i
        _ < (1 / 2 : ℝ) ^ i * (ε / 3) := hx
    have hxi : dist (f x (a i)) (Φ (a i)) < ε / 3 :=
      lt_of_mul_lt_mul_left hterm (by positivity)
    calc
      dist (f x b) (Φ b)
        ≤ dist (f x b) (f x (a i)) + dist (f x (a i)) (Φ (a i)) + dist (Φ (a i)) (Φ b) :=
            dist_triangle4 _ _ _ _
      _ = dist b (a i) + dist (f x (a i)) (Φ (a i)) + dist (a i) b := by
            rw [(f x).dist_apply, Φ.dist_apply]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hi hxi) hi'
      _ = ε := by ring

/-- Neighborhood basis characterization of the weak topology on `MeasureAlgebraAut μ` via
open `halmosDist`-balls. -/
theorem mem_nhds_iff_halmosDist [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    (ha : DenseRange a) {Φ : MeasureAlgebraAut μ} {U : Set (MeasureAlgebraAut μ)} :
    U ∈ 𝓝 Φ ↔ ∃ ε > 0, {Ψ | halmosDist a Ψ Φ < ε} ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ Ψ, halmosDist a Ψ Φ < (1 / 2 : ℝ) ^ n ∧ Ψ ∉ U :=
      fun n ↦ Set.not_subset.mp (hno ((1 / 2 : ℝ) ^ n) (by positivity))
    choose Ψ hΨ_lt hΨ_nmem using hex
    have hlim : Tendsto (fun n : ℕ ↦ halmosDist a (Ψ n) Φ) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ halmosDist_nonneg a (Ψ n) Φ) (fun n ↦ (hΨ_lt n).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    have htend : Tendsto Ψ atTop (𝓝 Φ) := (tendsto_iff_tendsto_halmosDist ha).mpr hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend hU)
    exact hΨ_nmem N (hN N le_rfl)
  · have htend : Tendsto (fun Ψ : MeasureAlgebraAut μ ↦ halmosDist a Ψ Φ) (𝓝 Φ) (𝓝 0) :=
      (tendsto_iff_tendsto_halmosDist ha).mp tendsto_id
    exact mem_of_superset (htend (Iio_mem_nhds hε)) hsub

/-- Open-set characterization of the weak topology on `MeasureAlgebraAut μ` via open
`halmosDist`-balls. -/
theorem isOpen_iff_halmosDist [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    (ha : DenseRange a) {U : Set (MeasureAlgebraAut μ)} :
    IsOpen U ↔ ∀ Φ ∈ U, ∃ ε > 0, {Ψ | halmosDist a Ψ Φ < ε} ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun Φ _ ↦ mem_nhds_iff_halmosDist ha

/-- Joint continuity of `(Φ, Ψ) ↦ halmosDist a Φ Ψ` on
`MeasureAlgebraAut μ × MeasureAlgebraAut μ`. -/
theorem continuous_halmosDist [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    (ha : DenseRange a) :
    Continuous (fun p : MeasureAlgebraAut μ × MeasureAlgebraAut μ ↦ halmosDist a p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨Φ₀, Ψ₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rw [nhds_prod_eq]
  have h1 : {Φ : MeasureAlgebraAut μ | halmosDist a Φ Φ₀ < ε / 2} ∈ 𝓝 Φ₀ :=
    (mem_nhds_iff_halmosDist ha).mpr ⟨ε / 2, half_pos hε, Subset.rfl⟩
  have h2 : {Ψ : MeasureAlgebraAut μ | halmosDist a Ψ Ψ₀ < ε / 2} ∈ 𝓝 Ψ₀ :=
    (mem_nhds_iff_halmosDist ha).mpr ⟨ε / 2, half_pos hε, Subset.rfl⟩
  filter_upwards [Filter.prod_mem_prod h1 h2] with ⟨Φ, Ψ⟩ ⟨hΦ, hΨ⟩
  change halmosDist a Φ Φ₀ < ε / 2 at hΦ
  change halmosDist a Ψ Ψ₀ < ε / 2 at hΨ
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith [halmosDist_triangle a Φ Φ₀ Ψ, halmosDist_triangle a Φ₀ Ψ₀ Ψ,
      halmosDist_comm a Ψ₀ Ψ]
  · linarith [halmosDist_triangle a Φ₀ Φ Ψ₀, halmosDist_triangle a Φ Ψ Ψ₀,
      halmosDist_comm a Φ₀ Φ]

private lemma cauchySeq_eval_of_halmosDist [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    (ha : DenseRange a) (u : ℕ → MeasureAlgebraAut μ)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, halmosDist a (u m) (u n) < ε)
    (b : MeasureAlgebra μ) :
    CauchySeq (fun n ↦ u n b) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (ha.closure_eq ▸ mem_univ b)
    (ε / 3) (by positivity)
  have hi' : dist (a i) b < ε / 3 := by rwa [dist_comm]
  obtain ⟨N, hN⟩ := hu ((1 / 2 : ℝ) ^ i * (ε / 3)) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn : dist (u m (a i)) (u n (a i)) < ε / 3 := by
    have hle := dist_apply_le_two_pow_mul_halmosDist a (u m) (u n) i
    have hlt : (2 : ℝ) ^ i * halmosDist a (u m) (u n) < (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * (ε / 3)) :=
      mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
    have hcancel : (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * (ε / 3)) = ε / 3 := by
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, one_mul]
    linarith
  calc
    dist (u m b) (u n b)
      ≤ dist (u m b) (u m (a i)) + dist (u m (a i)) (u n (a i)) + dist (u n (a i)) (u n b) :=
          dist_triangle4 _ _ _ _
    _ = dist b (a i) + dist (u m (a i)) (u n (a i)) + dist (a i) b := by
          rw [(u m).dist_apply, (u n).dist_apply]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hi hmn) hi'
    _ = ε := by ring

private lemma sup_symmDiff_sup_le_aux (x₁ x₂ y₁ y₂ : MeasureAlgebra μ) :
    (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
  rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
  refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
  · exact (le_symmDiff_sup_right x₁ x₂).trans
      (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
  · exact (le_symmDiff_sup_right y₁ y₂).trans
      (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  · exact (le_symmDiff_sup_left x₁ x₂).trans
      (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
  · exact (le_symmDiff_sup_left y₁ y₂).trans
      (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))

private lemma dist_sup_le_aux [IsFiniteMeasure μ] (x₁ x₂ y₁ y₂ : MeasureAlgebra μ) :
    dist (x₁ ⊔ y₁) (x₂ ⊔ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono (sup_symmDiff_sup_le_aux x₁ x₂ y₁ y₂)
  have h2 : ((x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)).measure ≤ (x₁ ∆ x₂).measure + (y₁ ∆ y₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (x₁ ∆ x₂) (y₁ ∆ y₂)).le
  have hf1 : (x₁ ∆ x₂).measure ≠ ∞ := by
    induction (x₁ ∆ x₂) using MeasureAlgebra.ind with | _ A _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ A
  have hf2 : (y₁ ∆ y₂).measure ≠ ∞ := by
    induction (y₁ ∆ y₂) using MeasureAlgebra.ind with | _ B _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ B
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

/-- Sequential completeness of `MeasureAlgebraAut μ` with respect to `halmosDist a` for any
dense sequence `a : ℕ → MeasureAlgebra μ`: every `halmosDist a`-Cauchy sequence converges in the
weak topology. -/
theorem cauchySeq_tendsto_of_halmosDist [IsFiniteMeasure μ] {a : ℕ → MeasureAlgebra μ}
    (ha : DenseRange a) (u : ℕ → MeasureAlgebraAut μ)
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, halmosDist a (u m) (u n) < ε) :
    ∃ Φ, Tendsto u atTop (𝓝 Φ) := by
  have hu_inv : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, halmosDist a (u m)⁻¹ (u n)⁻¹ < ε := by
    simpa only [halmosDist_inv] using hu
  have hF_cauchy : ∀ b : MeasureAlgebra μ, CauchySeq (fun n ↦ u n b) :=
    cauchySeq_eval_of_halmosDist ha u hu
  have hG_cauchy : ∀ b : MeasureAlgebra μ, CauchySeq (fun n ↦ (u n)⁻¹ b) :=
    cauchySeq_eval_of_halmosDist ha (fun n ↦ (u n)⁻¹) hu_inv
  choose F hF_tend using fun b ↦ cauchySeq_tendsto_of_complete (hF_cauchy b)
  choose G hG_tend using fun b ↦ cauchySeq_tendsto_of_complete (hG_cauchy b)
  have hadj : ∀ x y : MeasureAlgebra μ, dist (F x) y = dist x (G y) := fun x y ↦ by
    have h1 : Tendsto (fun n ↦ dist (u n x) y) atTop (𝓝 (dist (F x) y)) :=
      (hF_tend x).dist tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ dist x ((u n)⁻¹ y)) atTop (𝓝 (dist x (G y))) :=
      tendsto_const_nhds.dist (hG_tend y)
    have heq : (fun n ↦ dist (u n x) y) = fun n ↦ dist x ((u n)⁻¹ y) := by
      ext n
      calc
        dist (u n x) y = dist (u n x) ((u n) ((u n)⁻¹ y)) := by rw [apply_inv_apply]
        _ = dist x ((u n)⁻¹ y) := (u n).dist_apply _ _
    exact tendsto_nhds_unique h1 (heq ▸ h2)
  have hGF : ∀ x, G (F x) = x := fun x ↦
    dist_eq_zero.mp (by rw [dist_comm, ← hadj, dist_self])
  have hFG : ∀ y, F (G y) = y := fun y ↦
    dist_eq_zero.mp (by rw [hadj, dist_self])
  have hF_sup : ∀ x y, F (x ⊔ y) = F x ⊔ F y := fun x y ↦ by
    have h1 : Tendsto (fun n ↦ u n (x ⊔ y)) atTop (𝓝 (F (x ⊔ y))) := hF_tend (x ⊔ y)
    have h2 : Tendsto (fun n ↦ u n x ⊔ u n y) atTop (𝓝 (F x ⊔ F y)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hF_tend x) (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (hF_tend y) (ε / 2) (half_pos hε)] with n hnx hny
      calc
        dist (u n x ⊔ u n y) (F x ⊔ F y)
          ≤ dist (u n x) (F x) + dist (u n y) (F y) := dist_sup_le_aux _ _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hnx hny
        _ = ε := add_halves ε
    simp only [map_sup] at h1
    exact tendsto_nhds_unique h1 h2
  have hF_meas : ∀ x, (F x).measure = x.measure := fun x ↦ by
    have htoReal : (F x).measure.toReal = x.measure.toReal := by
      have hd : dist (F x) ⊥ = dist x ⊥ := by
        have h1 : Tendsto (fun n ↦ dist (u n x) ⊥) atTop (𝓝 (dist (F x) ⊥)) :=
          (hF_tend x).dist tendsto_const_nhds
        have hconst : (fun n ↦ dist (u n x) (⊥ : MeasureAlgebra μ)) = fun _ ↦ dist x ⊥ := by
          ext n
          calc
            dist (u n x) (⊥ : MeasureAlgebra μ)
              = dist (u n x) ((u n) ⊥) := by rw [(u n).map_bot]
            _ = dist x ⊥ := (u n).dist_apply x ⊥
        exact tendsto_nhds_unique h1 (hconst ▸ tendsto_const_nhds)
      simpa only [MeasureAlgebra.dist_eq, symmDiff_bot] using hd
    have hf1 : (F x).measure ≠ ∞ := by
      induction (F x) using MeasureAlgebra.ind with | _ A _ =>
      rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ A
    have hf2 : x.measure ≠ ∞ := by
      induction x using MeasureAlgebra.ind with | _ A _ =>
      rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ A
    exact (ENNReal.toReal_eq_toReal_iff' hf1 hf2).mp htoReal
  let Φ : MeasureAlgebraAut μ :=
    { toOrderIso :=
        { toFun := F
          invFun := G
          left_inv := hGF
          right_inv := hFG
          map_rel_iff' := fun {x y} ↦ by
            change F x ≤ F y ↔ x ≤ y
            rw [← sup_eq_right, ← sup_eq_right, ← hF_sup]
            exact ⟨fun h ↦ by simpa only [hGF] using congrArg G h, fun h ↦ congrArg F h⟩ }
      measure_map := hF_meas }
  refine ⟨Φ, ?_⟩
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]
  exact hF_tend

end HalmosMetric

/-! ### 2. Aperiodic Automorphisms and Point Realizations -/

section AperiodicAut

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measure-algebra automorphism `Φ : MeasureAlgebraAut μ` is *aperiodic* if for every `n ≥ 1`
and every nonzero element `a : MeasureAlgebra μ` (`⊥ < a`), there exists a nonzero element
`b ≤ a` (`⊥ < b`) such that `(Φ ^ n) b ⊓ b = ⊥`. -/
class IsAperiodic (Φ : MeasureAlgebraAut μ) : Prop where
  /-- Every positive-measure element admits a positive-measure subelement disjoint from its
  `n`-th iterate for each `n ≥ 1`. -/
  exists_disjoint_pow_le : ∀ (n : ℕ), 1 ≤ n → ∀ a : MeasureAlgebra μ, ⊥ < a →
    ∃ b ≤ a, ⊥ < b ∧ (Φ ^ n) b ⊓ b = ⊥

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.IsAperiodic`. -/
theorem isAperiodic_def (Φ : MeasureAlgebraAut μ) :
    IsAperiodic Φ ↔ ∀ (n : ℕ), 1 ≤ n → ∀ a : MeasureAlgebra μ, ⊥ < a →
      ∃ b ≤ a, ⊥ < b ∧ (Φ ^ n) b ⊓ b = ⊥ :=
  ⟨fun h ↦ h.exists_disjoint_pow_le, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `MeasureTheory.MeasureAlgebraAut.IsAperiodic`. -/
@[simp, grind =]
theorem isAperiodic_iff {Φ : MeasureAlgebraAut μ} :
    IsAperiodic Φ ↔ ∀ (n : ℕ), 1 ≤ n → ∀ a : MeasureAlgebra μ, ⊥ < a →
      ∃ b ≤ a, ⊥ < b ∧ (Φ ^ n) b ⊓ b = ⊥ :=
  isAperiodic_def Φ

/-- Aperiodicity of `Φ` implies aperiodicity of its inverse `Φ⁻¹`. -/
theorem IsAperiodic.inv (Φ : MeasureAlgebraAut μ) [hΦ : IsAperiodic Φ] : IsAperiodic Φ⁻¹ := by
  refine ⟨fun n hn a ha ↦ ?_⟩
  obtain ⟨b, hba, hb_pos, hdisj⟩ := hΦ.exists_disjoint_pow_le n hn a ha
  refine ⟨b, hba, hb_pos, ?_⟩
  rw [inv_pow]
  calc
    (Φ ^ n)⁻¹ b ⊓ b
      = (Φ ^ n)⁻¹ b ⊓ (Φ ^ n)⁻¹ ((Φ ^ n) b) := by rw [inv_apply_apply]
    _ = (Φ ^ n)⁻¹ (b ⊓ (Φ ^ n) b) := ((Φ ^ n)⁻¹.map_inf _ _).symm
    _ = (Φ ^ n)⁻¹ ⊥ := by rw [inf_comm, hdisj]
    _ = ⊥ := (Φ ^ n)⁻¹.map_bot

/-- The identity automorphism `1 : MeasureAlgebraAut μ` is never aperiodic when `μ ≠ 0`. -/
theorem not_isAperiodic_one [NeZero μ] : ¬ IsAperiodic (1 : MeasureAlgebraAut μ) := by
  intro h1
  obtain ⟨b, _, hb_pos, hdisj⟩ := h1.exists_disjoint_pow_le 1 le_rfl ⊤ bot_lt_top
  rw [one_pow, one_apply, inf_idem] at hdisj
  exact hb_pos.ne' hdisj

private lemma pow_apply_mk {Φ : MeasureAlgebraAut μ} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA))
    (n : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
    (Φ ^ n) (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (T^[n] ⁻¹' A) ((hT.measurable.iterate n) hA) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply, ih, ← hΦ (T^[n] ⁻¹' A) ((hT.measurable.iterate n) hA)]
    rfl

private lemma isAperiodic_of_realization_aux [StandardBorelSpace Ω]
    {Φ : MeasureAlgebraAut μ} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA)) :
    IsAperiodic Φ ↔ MeasureTheory.IsAperiodic T μ := by
  refine ⟨fun hΦap ↦ ?_, fun hTap ↦ ?_⟩
  · rw [MeasureTheory.isAperiodic_iff]
    have hsub : {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} =
        ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : Ω | T^[n] x = x} := by
      ext x
      simp
    rw [hsub]
    refine measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦ ?_
    let emb := embeddingReal Ω
    have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
    let P : Set Ω := {x : Ω | T^[n] x = x}
    have hP_eq : P = {x : Ω | emb (T^[n] x) = emb x} := by
      ext x
      exact hemb.injective.eq_iff.symm
    have hPm : MeasurableSet P :=
      hP_eq ▸ measurableSet_eq_fun (hemb.measurable.comp (hT.measurable.iterate n)) hemb.measurable
    by_contra hP0
    have ha : (⊥ : MeasureAlgebra μ) < MeasureAlgebra.mk μ P hPm := by
      rw [bot_lt_iff_ne_bot, Ne, MeasureAlgebra.mk_eq_bot_iff]
      exact hP0
    obtain ⟨b, hba, hb_pos, hdisj⟩ :=
      hΦap.exists_disjoint_pow_le n hn (MeasureAlgebra.mk μ P hPm) ha
    induction b using MeasureAlgebra.ind with | _ B hBm =>
    let B' : Set Ω := B ∩ P
    have hB'm : MeasurableSet B' := hBm.inter hPm
    have hBB' : MeasureAlgebra.mk μ B' hB'm = MeasureAlgebra.mk μ B hBm := by
      rw [MeasureAlgebra.mk_eq_mk_iff]
      have hsdiff : B' ∆ B = B \ P := by
        rw [symmDiff_def]
        ext x
        by_cases hxB : x ∈ B <;> by_cases hxP : x ∈ P <;> simp [B', hxB, hxP]
      rw [hsdiff]
      exact MeasureAlgebra.mk_le_mk_iff.mp hba
    have hB'_sub : B' ⊆ T^[n] ⁻¹' B' := fun x ⟨hxB, hxP⟩ ↦ by
      change T^[n] x ∈ B ∩ P
      have hfix : T^[n] x = x := hxP
      rw [hfix]
      exact ⟨hxB, hxP⟩
    have hinter_eq : (T^[n] ⁻¹' B') ∩ B' = B' := inter_eq_right.mpr hB'_sub
    rw [← hBB', pow_apply_mk hT hΦ n B' hB'm, ← MeasureAlgebra.mk_inter] at hdisj
    have hmk_eq : MeasureAlgebra.mk μ ((T^[n] ⁻¹' B') ∩ B')
        (((hT.measurable.iterate n) hB'm).inter hB'm) = MeasureAlgebra.mk μ B' hB'm := by
      simp [hinter_eq]
    rw [hmk_eq, hBB'] at hdisj
    exact hb_pos.ne' hdisj
  · refine ⟨fun n hn a ha ↦ ?_⟩
    induction a using MeasureAlgebra.ind with | _ A hAm =>
    have hμA : 0 < μ A := by
      rw [← MeasureAlgebra.measure_mk A hAm, MeasureAlgebra.measure_pos_iff]
      exact ha.ne'
    have hTn_ap : MeasureTheory.IsAperiodic (T^[n]) μ := by
      rw [MeasureTheory.isAperiodic_iff_measure_periodicPts_eq_zero]
      refine measure_mono_null (fun x ⟨m, hm, hmx⟩ ↦ ?_)
        (MeasureTheory.IsAperiodic.measure_periodicPts (T := T) (μ := μ))
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      change T^[n * m] x = x
      rw [Function.iterate_mul]
      exact hmx
    obtain ⟨B, hBm, hBA, hBpos, hBdisj⟩ :=
      exists_measurable_subset_pos_disjoint_iterate_preimage (hT.measurable.iterate n) 2 hAm hμA
    refine ⟨MeasureAlgebra.mk μ B hBm, ?_, ?_, ?_⟩
    · rw [MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr hBA, measure_empty]
    · rw [bot_lt_iff_ne_bot, Ne, MeasureAlgebra.mk_eq_bot_iff]
      exact hBpos.ne'
    · rw [pow_apply_mk hT hΦ n B hBm, ← MeasureAlgebra.mk_inter, MeasureAlgebra.mk_eq_bot_iff]
      have hd1 : Disjoint B ((T^[n])^[1] ⁻¹' B) := hBdisj 1 le_rfl (by norm_num)
      rw [Function.iterate_one] at hd1
      rw [hd1.symm.inter_eq, measure_empty]

/-- Equivalence between Boolean aperiodicity of `ofMeasurePreserving T S hT hS hST hTS` and
point-transformation aperiodicity `MeasureTheory.IsAperiodic T μ` on a standard Borel space. -/
theorem isAperiodic_ofMeasurePreserving_iff [StandardBorelSpace Ω]
    (T S : Ω → Ω) (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id) :
    IsAperiodic (ofMeasurePreserving T S hT hS hST hTS) ↔ MeasureTheory.IsAperiodic T μ :=
  isAperiodic_of_realization_aux hT (ofMeasurePreserving_apply T S hT hS hST hTS)

/-- If `(T, S)` is a point realization of `Φ` on a standard Borel space and `T` is aperiodic,
then `Φ` is aperiodic in `MeasureAlgebraAut μ`. -/
theorem IsAperiodic.of_realization [StandardBorelSpace Ω]
    (Φ : MeasureAlgebraAut μ) {T S : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA))
    [hTap : MeasureTheory.IsAperiodic T μ] :
    IsAperiodic Φ := by
  have heq : ofMeasurePreserving T S hT hS hST hTS = Φ := by
    ext q
    induction q using MeasureAlgebra.ind with | _ A hA =>
    rw [ofMeasurePreserving_apply, hΦ A hA]
  exact heq ▸ (isAperiodic_ofMeasurePreserving_iff T S hT hS hST hTS).mpr hTap

/-- If `Φ : MeasureAlgebraAut μ` is aperiodic on a standard Borel space, then any point
realization `(T, S)` of `Φ` satisfies `MeasureTheory.IsAperiodic T μ`. -/
theorem IsAperiodic.to_realization [StandardBorelSpace Ω]
    (Φ : MeasureAlgebraAut μ) [hΦap : IsAperiodic Φ] {T S : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA)) :
    MeasureTheory.IsAperiodic T μ := by
  have heq : ofMeasurePreserving T S hT hS hST hTS = Φ := by
    ext q
    induction q using MeasureAlgebra.ind with | _ A hA =>
    rw [ofMeasurePreserving_apply, hΦ A hA]
  exact (isAperiodic_ofMeasurePreserving_iff T S hT hS hST hTS).mp (heq ▸ hΦap)

end AperiodicAut

/-! ### 3. Rokhlin's Lemma for Point Realizations and Measure-Algebra Automorphisms -/

section RokhlinTowers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurableEquiv_iterate_symm_apply {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (y : Y) :
    (T : Y → Y)^[n] ((T.symm : Y → Y)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm y), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (y : Y) :
    (T.symm : Y → Y)^[n] ((T : Y → Y)^[n] y) = y :=
  measurableEquiv_iterate_symm_apply T.symm n y

private lemma measurableEquiv_iterate_image_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (B : Set Y) :
    (T : Y → Y)^[n] '' B = (T.symm : Y → Y)^[n] ⁻¹' B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(T.symm : Y → Y)^[n] y, hy, measurableEquiv_iterate_symm_apply T n y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hz

private lemma measurePreserving_image_iterate {Y : Type*} [MeasurableSpace Y] {T : Y ≃ᵐ Y}
    {ν : Measure Y} (hT : MeasurePreserving T ν ν) {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    ν ((T : Y → Y)^[n] '' B) = ν B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

private lemma exists_aperiodic_invertible_full_domain [StandardBorelSpace Ω]
    {T₀ S₀ : Ω → Ω} (hT₀ : MeasurePreserving T₀ μ μ) (hS₀ : MeasurePreserving S₀ μ μ)
    (hST : S₀ ∘ T₀ =ᵐ[μ] id) (hTS : T₀ ∘ S₀ =ᵐ[μ] id)
    (hPer : μ (Function.periodicPts T₀) = 0) :
    ∃ M : Set Ω, MeasurableSet M ∧ μ M = 0 ∧
      ∀ ⦃x : Ω⦄, x ∉ M → S₀ (T₀ x) = x ∧ T₀ (S₀ x) = x ∧
        x ∉ Function.periodicPts T₀ ∧ T₀ x ∉ M ∧ S₀ x ∉ M := by
  let emb := embeddingReal Ω
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
  let E₁ : Set Ω := {x : Ω | S₀ (T₀ x) ≠ x}
  let E₂ : Set Ω := {x : Ω | T₀ (S₀ x) ≠ x}
  have hE₁_eq : E₁ = {x : Ω | emb (S₀ (T₀ x)) = emb x}ᶜ := by
    ext x
    simp [E₁, hemb.injective.eq_iff]
  have hE₂_eq : E₂ = {x : Ω | emb (T₀ (S₀ x)) = emb x}ᶜ := by
    ext x
    simp [E₂, hemb.injective.eq_iff]
  have hE₁_meas : MeasurableSet E₁ :=
    hE₁_eq ▸ (measurableSet_eq_fun (hemb.measurable.comp (hS₀.measurable.comp hT₀.measurable))
      hemb.measurable).compl
  have hE₂_meas : MeasurableSet E₂ :=
    hE₂_eq ▸ (measurableSet_eq_fun (hemb.measurable.comp (hT₀.measurable.comp hS₀.measurable))
      hemb.measurable).compl
  have hE₁_null : μ E₁ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hST] with x hx
    simpa [E₁] using hx
  have hE₂_null : μ E₂ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hTS] with x hx
    simpa [E₂] using hx
  have hPer_eq : Function.periodicPts T₀ =
      ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : Ω | emb (T₀^[n] x) = emb x} := by
    ext x
    simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
      mem_iUnion, mem_ofPred_eq, exists_prop, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,
      hemb.injective.eq_iff]
  have hPer_meas : MeasurableSet (Function.periodicPts T₀) :=
    hPer_eq ▸ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun (hemb.measurable.comp (hT₀.measurable.iterate n)) hemb.measurable
  let E₀ : Set Ω := E₁ ∪ E₂ ∪ Function.periodicPts T₀
  have hE₀_meas : MeasurableSet E₀ := (hE₁_meas.union hE₂_meas).union hPer_meas
  have hE₀_null : μ E₀ = 0 :=
    measure_union_null (measure_union_null hE₁_null hE₂_null) hPer
  let M : Set Ω := (⋃ n : ℕ, T₀^[n] ⁻¹' E₀) ∪ (⋃ n : ℕ, S₀^[n] ⁻¹' E₀)
  have hM_meas : MeasurableSet M :=
    (MeasurableSet.iUnion fun n ↦ (hT₀.measurable.iterate n) hE₀_meas).union
      (MeasurableSet.iUnion fun n ↦ (hS₀.measurable.iterate n) hE₀_meas)
  have hM_null : μ M = 0 := by
    refine measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
    · rw [(hT₀.iterate n).measure_preimage hE₀_meas.nullMeasurableSet, hE₀_null]
    · rw [(hS₀.iterate n).measure_preimage hE₀_meas.nullMeasurableSet, hE₀_null]
  refine ⟨M, hM_meas, hM_null, fun x hxM ↦ ?_⟩
  have hxE₀ : x ∉ E₀ := fun hx ↦ hxM (Or.inl (mem_iUnion.mpr ⟨0, hx⟩))
  have hST_x : S₀ (T₀ x) = x := by_contra fun h ↦ hxE₀ (Or.inl (Or.inl h))
  have hTS_x : T₀ (S₀ x) = x := by_contra fun h ↦ hxE₀ (Or.inl (Or.inr h))
  have hxPer : x ∉ Function.periodicPts T₀ := fun h ↦ hxE₀ (Or.inr h)
  have hTx : T₀ x ∉ M := by
    rintro (h | h)
    · rcases mem_iUnion.mp h with ⟨n, hn⟩
      exact hxM (Or.inl (mem_iUnion.mpr
        ⟨n + 1, by simpa only [mem_preimage, iterate_succ_apply] using hn⟩))
    · rcases mem_iUnion.mp h with ⟨n, hn⟩
      cases n with
      | zero => exact hxM (Or.inl (mem_iUnion.mpr ⟨1, by simpa using hn⟩))
      | succ k => exact hxM (Or.inr (mem_iUnion.mpr
          ⟨k, by simpa only [mem_preimage, iterate_succ_apply, hST_x] using hn⟩))
  have hSx : S₀ x ∉ M := by
    rintro (h | h)
    · rcases mem_iUnion.mp h with ⟨n, hn⟩
      cases n with
      | zero => exact hxM (Or.inr (mem_iUnion.mpr ⟨1, by simpa using hn⟩))
      | succ k => exact hxM (Or.inl (mem_iUnion.mpr
          ⟨k, by simpa only [mem_preimage, iterate_succ_apply, hTS_x] using hn⟩))
    · rcases mem_iUnion.mp h with ⟨n, hn⟩
      exact hxM (Or.inr (mem_iUnion.mpr
        ⟨n + 1, by simpa only [mem_preimage, iterate_succ_apply] using hn⟩))
  exact ⟨hST_x, hTS_x, hxPer, hTx, hSx⟩

/-- **Rokhlin's Lemma for arbitrary point realizations**: for an aperiodic automorphism
`Φ : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)`, any point realization `(T₀, S₀)`
of `Φ`, any `1 ≤ N`, and any `0 < ε`, there exists a measurable base `B ⊆ Ω` whose `N` forward
images `T₀^[j] '' B` are pairwise disjoint, measurable, of equal measure `μ B`, shift cleanly
along `T₀`, admit exact pointwise inverses via `S₀^[j]`, and cover `Ω` up to measure `< ε`. -/
theorem IsAperiodic.exists_rokhlin_tower_of_realization [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] (Φ : MeasureAlgebraAut μ) [hΦap : IsAperiodic Φ]
    (T₀ S₀ : Ω → Ω) (hT₀ : MeasurePreserving T₀ μ μ) (hS₀ : MeasurePreserving S₀ μ μ)
    (hST : S₀ ∘ T₀ =ᵐ[μ] id) (hTS : T₀ ∘ S₀ =ᵐ[μ] id)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T₀ ⁻¹' A) (hT₀.measurable hA) = Φ (MeasureAlgebra.mk μ A hA))
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set Ω, MeasurableSet B ∧
      Pairwise (Disjoint on fun j : Fin N ↦ T₀^[j.val] '' B) ∧
      (∀ j : Fin N, MeasurableSet (T₀^[j.val] '' B)) ∧
      (∀ j : Fin N, μ (T₀^[j.val] '' B) = μ B) ∧
      (∀ j : Fin N, j.val + 1 < N → T₀ '' (T₀^[j.val] '' B) = T₀^[j.val + 1] '' B) ∧
      (∀ j : Fin N, ∀ x ∈ T₀^[j.val] '' B, S₀^[j.val] x ∈ B ∧ T₀^[j.val] (S₀^[j.val] x) = x) ∧
      μ (Set.univ \ ⋃ j : Fin N, T₀^[j.val] '' B) < ε := by
  have hTap : MeasureTheory.IsAperiodic T₀ μ := IsAperiodic.to_realization Φ hT₀ hS₀ hST hTS hΦ
  obtain ⟨M, hM_meas, hM_null, hM_prop⟩ :=
    exists_aperiodic_invertible_full_domain hT₀ hS₀ hST hTS hTap.measure_periodicPts
  let Y : Type _ := {x : Ω // x ∉ M}
  have hval_emb : MeasurableEmbedding (Subtype.val : Y → Ω) :=
    MeasurableEmbedding.subtypeVal hM_meas.compl
  let ν : Measure Y := μ.comap Subtype.val
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hval_emb.comap_apply, image_univ, Subtype.range_coe_subtype]
    change μ Mᶜ = 1
    rw [measure_compl hM_meas (measure_ne_top μ M), hM_null, measure_univ, tsub_zero]
  let T_Y : Y ≃ᵐ Y :=
    { toFun := fun y ↦ ⟨T₀ y.val, (hM_prop y.property).2.2.2.1⟩
      invFun := fun y ↦ ⟨S₀ y.val, (hM_prop y.property).2.2.2.2⟩
      left_inv := fun y ↦ Subtype.ext (hM_prop y.property).1
      right_inv := fun y ↦ Subtype.ext (hM_prop y.property).2.1
      measurable_toFun :=
        hval_emb.measurable_comp_iff.mp (hT₀.measurable.comp measurable_subtypeVal)
      measurable_invFun :=
        hval_emb.measurable_comp_iff.mp (hS₀.measurable.comp measurable_subtypeVal) }
  have hTY_mp : MeasurePreserving T_Y ν ν := by
    refine ⟨T_Y.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply T_Y.measurable hA, hval_emb.comap_apply, hval_emb.comap_apply]
    have himg_eq : Subtype.val '' (T_Y ⁻¹' A) =ᵐ[μ] T₀ ⁻¹' (Subtype.val '' A) := by
      change ∀ᵐ x ∂μ, x ∈ Subtype.val '' (T_Y ⁻¹' A) ↔ x ∈ T₀ ⁻¹' (Subtype.val '' A)
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hM_null
      by_contra hxM
      apply hx
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hyA, rfl⟩
        exact ⟨T_Y y, hyA, rfl⟩
      · rintro ⟨y, hyA, hyx⟩
        refine ⟨⟨x, hxM⟩, ?_, rfl⟩
        change T_Y ⟨x, hxM⟩ ∈ A
        have hEq : T_Y ⟨x, hxM⟩ = y := Subtype.ext hyx.symm
        rwa [hEq]
    rw [measure_congr himg_eq,
      hT₀.measure_preimage (hval_emb.measurableSet_image.mpr hA).nullMeasurableSet]
  have hTY_iter : ∀ (k : ℕ) (y : Y), ((T_Y : Y → Y)^[k] y).val = T₀^[k] y.val := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have hTY_symm_iter : ∀ (k : ℕ) (y : Y), ((T_Y.symm : Y → Y)^[k] y).val = S₀^[k] y.val :=
    fun k y ↦ by
      induction k generalizing y with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have hTY_ap : MeasureTheory.IsAperiodic (T_Y : Y → Y) ν := by
    refine MeasureTheory.IsAperiodic.of_periodicPts_eq_empty ?_
    refine eq_empty_iff_forall_notMem.mpr fun y ⟨n, hn, hny⟩ ↦
      (hM_prop y.property).2.2.1 ⟨n, hn, ?_⟩
    change T₀^[n] y.val = y.val
    rw [← hTY_iter n y]
    exact congrArg Subtype.val hny
  obtain ⟨B_Y, hBY_meas, hBY_disj, hBY_err⟩ :=
    MeasureTheory.exists_rokhlin_tower hTY_mp hN hε
  let B : Set Ω := Subtype.val '' B_Y
  have hBm : MeasurableSet B := hval_emb.measurableSet_image.mpr hBY_meas
  have himg_j : ∀ j : ℕ, T₀^[j] '' B = Subtype.val '' ((T_Y : Y → Y)^[j] '' B_Y) := by
    intro j
    ext x
    simp only [B, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
      exact ⟨(T_Y : Y → Y)^[j] y₀, ⟨y₀, hy₀, rfl⟩, hTY_iter j y₀⟩
    · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
      exact ⟨y₀.val, ⟨y₀, hy₀, rfl⟩, (hTY_iter j y₀).symm⟩
  have hBY_img_meas : ∀ j : ℕ, MeasurableSet ((T_Y : Y → Y)^[j] '' B_Y) := fun j ↦ by
    rw [measurableEquiv_iterate_image_eq_preimage]
    exact (T_Y.symm.measurable.iterate j) hBY_meas
  refine ⟨B, hBm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change Disjoint (T₀^[i.val] '' B) (T₀^[j.val] '' B)
    rw [himg_j i.val, himg_j j.val]
    refine Set.disjoint_left.mpr fun _ ⟨y₁, hy₁, hy₁x⟩ ⟨y₂, hy₂, hy₂x⟩ ↦
      Set.disjoint_left.mp (hBY_disj hij) hy₁
        (Subtype.coe_injective (hy₁x.trans hy₂x.symm) ▸ hy₂)
  · intro j
    rw [himg_j j.val]
    exact hval_emb.measurableSet_image.mpr (hBY_img_meas j.val)
  · intro j
    rw [himg_j j.val, ← hval_emb.comap_apply,
      measurePreserving_image_iterate hTY_mp hBY_meas j.val, hval_emb.comap_apply]
  · intro j _
    rw [← Set.image_comp, ← Function.iterate_succ']
  · intro j x hx
    rw [himg_j j.val] at hx
    rcases hx with ⟨y, ⟨y₀, hy₀, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hTY_symm_iter j.val _, measurableEquiv_symm_iterate_apply]
      exact ⟨y₀, hy₀, rfl⟩
    · rw [← hTY_symm_iter j.val _, measurableEquiv_symm_iterate_apply, hTY_iter j.val y₀]
  · let U : Set Ω := ⋃ j : Fin N, T₀^[j.val] '' B
    let U_Y : Set Y := ⋃ j : Fin N, (T_Y : Y → Y)^[j.val] '' B_Y
    have hU_eq : U = Subtype.val '' U_Y := by
      simp only [U, U_Y, himg_j, Set.image_iUnion]
    have hcompl_sub : Set.univ \ U ⊆ M ∪ (Subtype.val '' (Set.univ \ U_Y)) := by
      rintro x ⟨_, hxU⟩
      by_cases hxM : x ∈ M
      · exact Or.inl hxM
      · refine Or.inr ⟨⟨x, hxM⟩, ⟨trivial, fun hxUY ↦ hxU ?_⟩, rfl⟩
        rw [hU_eq]
        exact ⟨⟨x, hxM⟩, hxUY, rfl⟩
    calc
      μ (Set.univ \ ⋃ j : Fin N, T₀^[j.val] '' B)
        = μ (Set.univ \ U) := rfl
      _ ≤ μ (M ∪ Subtype.val '' (Set.univ \ U_Y)) := measure_mono hcompl_sub
      _ ≤ μ M + μ (Subtype.val '' (Set.univ \ U_Y)) := measure_union_le _ _
      _ = 0 + ν (Set.univ \ U_Y) := by rw [hM_null, ← hval_emb.comap_apply]
      _ = ν (Set.univ \ U_Y) := zero_add _
      _ < ε := hBY_err

private lemma iterate_inv_comp_ae {T S : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hST : S ∘ T =ᵐ[μ] id) (k : ℕ) :
    S^[k] ∘ T^[k] =ᵐ[μ] id := by
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    have hstep : (fun x ↦ S^[k] (S (T (T^[k] x)))) =ᵐ[μ] fun x ↦ S^[k] (T^[k] x) := by
      have h1 := (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hST
      filter_upwards [h1] with x hx
      exact congrArg (S^[k]) hx
    have heq : S^[k + 1] ∘ T^[k + 1] = fun x ↦ S^[k] (S (T (T^[k] x))) := by
      ext x
      rw [comp_apply, iterate_succ_apply, iterate_succ_apply']
    exact (heq ▸ hstep).trans ih

/-- **Measure-algebra Rokhlin tower**: for an aperiodic automorphism `Φ : MeasureAlgebraAut μ` on
a standard probability space `(Ω, μ)`, every `1 ≤ N`, and every `0 < ε`, there exists
`b : MeasureAlgebra μ` whose `N` iterates `(Φ ^ j.1) b` (`j : Fin N`) are pairwise disjoint and
whose join covers `⊤` up to measure `< ε`. -/
theorem IsAperiodic.exists_rokhlin_tower_measureAlgebra [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] (Φ : MeasureAlgebraAut μ) [hΦap : IsAperiodic Φ]
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ≥0∞} (hε : 0 < ε) :
    let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := μ)
    ∃ b : MeasureAlgebra μ, Pairwise (Disjoint on fun j : Fin N ↦ (Φ ^ j.val) b) ∧
      (⊤ \ ⨆ j : Fin N, (Φ ^ j.val) b).measure < ε := by
  let _ := MeasureAlgebra.completeBooleanAlgebraOfSFinite (μ := μ)
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨T₀, S₀, hT₀, hS₀, hST, hTS, hΦ_real⟩ := Φ.exists_measurePreserving_realization
  have hΦinv_real : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (S₀ ⁻¹' A) (hS₀.measurable hA) = Φ⁻¹ (MeasureAlgebra.mk μ A hA) := by
    intro A hA
    apply Φ.toOrderIso.injective
    rw [toOrderIso_apply, toOrderIso_apply, apply_inv_apply,
      ← hΦ_real (S₀ ⁻¹' A) (hS₀.measurable hA), MeasureAlgebra.mk_eq_mk_iff,
      measure_symmDiff_eq_zero_iff]
    filter_upwards [hST] with x hx
    simp only [mem_preimage]
    rw [← comp_apply (f := S₀) (g := T₀), hx, id_eq]
  have hΦinv_ap : IsAperiodic Φ⁻¹ := IsAperiodic.inv Φ
  obtain ⟨B, hBm, hdisj, himg_meas, _, _, hinv_pt, herr⟩ :=
    IsAperiodic.exists_rokhlin_tower_of_realization Φ⁻¹ S₀ T₀ hS₀ hT₀ hTS hST hΦinv_real hN hε
  let b : MeasureAlgebra μ := MeasureAlgebra.mk μ B hBm
  have hiter_eq : ∀ j : Fin N,
      (Φ ^ j.val) b = MeasureAlgebra.mk μ (S₀^[j.val] '' B) (himg_meas j) := by
    intro j
    rw [pow_apply_mk hT₀ hΦ_real j.val B hBm, MeasureAlgebra.mk_eq_mk_iff,
      measure_symmDiff_eq_zero_iff]
    filter_upwards [iterate_inv_comp_ae hT₀ hST j.val] with x hx
    exact ⟨fun hxT ↦ ⟨T₀^[j.val] x, hxT, hx⟩, fun hxS ↦ (hinv_pt j x hxS).1⟩
  refine ⟨b, fun i j hij ↦ ?_, ?_⟩
  · change Disjoint ((Φ ^ i.val) b) ((Φ ^ j.val) b)
    rw [hiter_eq i, hiter_eq j, MeasureAlgebra.disjoint_mk_iff]
    exact (hdisj hij).aedisjoint
  · have hsup_eq : (⨆ j : Fin N, (Φ ^ j.val) b) =
        MeasureAlgebra.cSup (fun j : Fin N ↦ (Φ ^ j.val) b) :=
      isLUB_iSup.unique (MeasureAlgebra.isLUB_range_cSup _)
    have hcSup_eq : MeasureAlgebra.cSup (fun j : Fin N ↦ (Φ ^ j.val) b) =
        MeasureAlgebra.mk μ (⋃ j : Fin N, S₀^[j.val] '' B) (.iUnion himg_meas) := by
      rw [show (fun j : Fin N ↦ (Φ ^ j.val) b) =
          fun j : Fin N ↦ MeasureAlgebra.mk μ (S₀^[j.val] '' B) (himg_meas j) from
        funext hiter_eq, MeasureAlgebra.cSup_mk]
    rw [hsup_eq, hcSup_eq, ← MeasureAlgebra.mk_univ μ, ← MeasureAlgebra.mk_sdiff,
      MeasureAlgebra.measure_mk]
    exact herr

end RokhlinTowers

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses on the Unit Circle -/

section Witnesses

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

private lemma iterate_add_left_unitAddCircle (α : UnitAddCircle) (n : ℕ) (x : UnitAddCircle) :
    (α + ·)^[n] x = n • α + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, succ_nsmul]
    abel

private lemma periodicPts_irrational_rotation_unitAddCircle :
    Function.periodicPts (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·) = ∅ := by
  ext x
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hfix
  rw [iterate_add_left_unitAddCircle, add_eq_right, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    AddCircle.coe_eq_zero_iff] at hfix
  rcases hfix with ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrat : Real.sqrt 2 = ((k : ℚ) / (n : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hn0 (by linarith)
  exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩

/-- Domain-authentic `[Nontrivial]` witness on `(UnitAddCircle, AddCircle.haarAddCircle)`:
irrational circle rotation by `√2` induces an aperiodic automorphism
`Φ : MeasureAlgebraAut AddCircle.haarAddCircle`, whereas `1` is not aperiodic and
`0 < halmosDist a Φ 1` for a dense sequence `a : ℕ → MeasureAlgebra AddCircle.haarAddCircle`. -/
theorem exists_nontrivial_aperiodic_halmosDist_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → MeasureAlgebra μ) (Φ : MeasureAlgebraAut μ),
      DenseRange a ∧ IsAperiodic Φ ∧ ¬ IsAperiodic (1 : MeasureAlgebraAut μ) ∧
        0 < halmosDist a Φ 1 := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let α : UnitAddCircle := (Real.sqrt 2 : ℝ)
  let T : UnitAddCircle → UnitAddCircle := (α + ·)
  let S : UnitAddCircle → UnitAddCircle := (-α + ·)
  have hT_mp : MeasurePreserving T μ μ := measurePreserving_add_left μ α
  have hS_mp : MeasurePreserving S μ μ := measurePreserving_add_left μ (-α)
  have hST : S ∘ T =ᵐ[μ] id := EventuallyEq.of_eq <| by
    ext x
    simp [S, T]
  have hTS : T ∘ S =ᵐ[μ] id := EventuallyEq.of_eq <| by
    ext x
    simp [S, T]
  have hTap : MeasureTheory.IsAperiodic T μ :=
    MeasureTheory.IsAperiodic.of_periodicPts_eq_empty
      periodicPts_irrational_rotation_unitAddCircle
  let Φ : MeasureAlgebraAut μ := ofMeasurePreserving T S hT_mp hS_mp hST hTS
  have hΦap : IsAperiodic Φ :=
    (isAperiodic_ofMeasurePreserving_iff T S hT_mp hS_mp hST hTS).mpr hTap
  let a : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
  have ha : DenseRange a := denseRange_denseSeq (MeasureAlgebra μ)
  have hnot1 : ¬ IsAperiodic (1 : MeasureAlgebraAut μ) := not_isAperiodic_one
  have hpos : 0 < halmosDist a Φ 1 := (halmosDist_pos_iff ha).mpr fun h ↦ hnot1 (h ▸ hΦap)
  exact ⟨UnitAddCircle, inferInstance, inferInstance, nontrivial_unitAddCircle, μ,
    inferInstance, a, Φ, ha, hΦap, hnot1, hpos⟩

end Witnesses

end MeasureTheory.MeasureAlgebraAut
