module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SetSemiring

import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Strong and Weak Mixing of Measure-Preserving Transformations

This module develops strong mixing and weak mixing for measure-preserving transformations of finite
measure spaces:

1. **Definitions, finiteness guards, and probability specializations**:
   `MeasureTheory.IsStronglyMixing` and `MeasureTheory.IsWeaklyMixing` include `IsFiniteMeasure μ`
   (guarding against `Measure.real ⊤ = 0` on infinite measures) and are formulated symmetrically via
   `Measure.real` (`μ.real`) without division by `μ.real Set.univ`, together with
   `[IsFiniteMeasure μ]` and `[IsProbabilityMeasure μ]` characterizations.
2. **Implication hierarchy and factor invariance**: `IsStronglyMixing → IsWeaklyMixing → Ergodic`,
   descent along measure-preserving semiconjugacies, and invariance under measurable conjugacy.
3. **Generating set-semiring criteria and Koopman $L^2$ characterization**: strong and weak mixing
   from a generating `IsSetSemiring` covering `(X, μ)` modulo null sets, and equivalence of strong
   mixing with asymptotic decorrelation on $L^2(\mu)$ and `Lp ℝ 2 μ`.

Cartesian products, the diagonal square characterization of weak mixing, and one-sided Bernoulli
shifts are developed in `PaperLib.Analysis.LectureErgodicTransformations.ProductMixing`.

## Main declarations

- `MeasureTheory.IsStronglyMixing`, `MeasureTheory.isStronglyMixing_def`,
  `MeasureTheory.isStronglyMixing_iff`, `MeasureTheory.IsStronglyMixing.isFiniteMeasure`,
  `MeasureTheory.IsStronglyMixing.measurePreserving`,
  `MeasureTheory.IsStronglyMixing.tendsto_measureReal_inter`,
  `MeasureTheory.isStronglyMixing_iff_of_isFiniteMeasure`,
  `MeasureTheory.isStronglyMixing_prob_iff`.
- `MeasureTheory.IsWeaklyMixing`, `MeasureTheory.isWeaklyMixing_def`,
  `MeasureTheory.isWeaklyMixing_iff`, `MeasureTheory.IsWeaklyMixing.isFiniteMeasure`,
  `MeasureTheory.IsWeaklyMixing.measurePreserving`,
  `MeasureTheory.IsWeaklyMixing.tendsto_cesaro_abs_sub`,
  `MeasureTheory.isWeaklyMixing_iff_of_isFiniteMeasure`, `MeasureTheory.isWeaklyMixing_prob_iff`.
- `MeasureTheory.IsStronglyMixing.isWeaklyMixing`, `MeasureTheory.IsWeaklyMixing.ergodic`,
  `MeasureTheory.IsStronglyMixing.ergodic`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_of_semiconj`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_of_semiconj`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_conjugate_iff`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_conjugate_iff`.
- `MeasureTheory.IsStronglyMixing.of_generateFrom_isSetSemiring`,
  `MeasureTheory.isStronglyMixing_iff_of_generateFrom_isSetSemiring`,
  `MeasureTheory.IsWeaklyMixing.of_generateFrom_isSetSemiring`,
  `MeasureTheory.isWeaklyMixing_iff_of_generateFrom_isSetSemiring`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_compMeasurePreserving`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate`.

## Source correspondence

- `MeasureTheory.IsStronglyMixing`, `MeasureTheory.IsWeaklyMixing`.
-:
  `MeasureTheory.IsStronglyMixing`, `MeasureTheory.isStronglyMixing_def`,
  `MeasureTheory.isStronglyMixing_iff`, `MeasureTheory.IsStronglyMixing.isFiniteMeasure`,
  `MeasureTheory.IsStronglyMixing.measurePreserving`,
  `MeasureTheory.IsStronglyMixing.tendsto_measureReal_inter`,
  `MeasureTheory.isStronglyMixing_iff_of_isFiniteMeasure`,
  `MeasureTheory.isStronglyMixing_prob_iff`,
  `MeasureTheory.IsWeaklyMixing`, `MeasureTheory.isWeaklyMixing_def`,
  `MeasureTheory.isWeaklyMixing_iff`, `MeasureTheory.IsWeaklyMixing.isFiniteMeasure`,
  `MeasureTheory.IsWeaklyMixing.measurePreserving`,
  `MeasureTheory.IsWeaklyMixing.tendsto_cesaro_abs_sub`,
  `MeasureTheory.isWeaklyMixing_iff_of_isFiniteMeasure`, `MeasureTheory.isWeaklyMixing_prob_iff`.
- `MeasureTheory.IsStronglyMixing.isWeaklyMixing`,
  `MeasureTheory.IsWeaklyMixing.ergodic`, `MeasureTheory.IsStronglyMixing.ergodic`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_of_semiconj`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_of_semiconj`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_conjugate_iff`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_conjugate_iff`.
-:
  `MeasureTheory.IsStronglyMixing.of_generateFrom_isSetSemiring`,
  `MeasureTheory.isStronglyMixing_iff_of_generateFrom_isSetSemiring`,
  `MeasureTheory.IsWeaklyMixing.of_generateFrom_isSetSemiring`,
  `MeasureTheory.isWeaklyMixing_iff_of_generateFrom_isSetSemiring`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_compMeasurePreserving`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate`.

## References

* Valery V. Ryzhikov, *Mixing sets for rigid transformations*, arXiv:2104.12705 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ENNReal symmDiff Topology InnerProductSpace

namespace MeasureTheory

/-! ### 1. Definitions of strong and weak mixing -/

section Defs

variable {X : Type*} [MeasurableSpace X]

/-- A transformation `T : X → X` of a measurable space `X` equipped with a measure `μ` is
**strongly mixing** if `μ` is a finite measure, `T` preserves `μ`, and for all measurable sets
`A, B ⊆ X`, `μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ` converges to `μ.real A * μ.real B` as
`n → ∞`. -/
def IsStronglyMixing (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
    ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
        atTop (𝓝 (μ.real A * μ.real B))

/-- Definitional equality unfolding `MeasureTheory.IsStronglyMixing`. -/
lemma isStronglyMixing_def (T : X → X) (μ : Measure X) :
    IsStronglyMixing T μ =
      (IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
            atTop (𝓝 (μ.real A * μ.real B))) := by rfl

/-- Logical characterization of `MeasureTheory.IsStronglyMixing`. -/
@[simp, grind =]
lemma isStronglyMixing_iff {T : X → X} {μ : Measure X} :
    IsStronglyMixing T μ ↔
      IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
            atTop (𝓝 (μ.real A * μ.real B)) := by rfl

/-- A measure admitting a strongly mixing transformation is finite. -/
lemma IsStronglyMixing.isFiniteMeasure {T : X → X} {μ : Measure X} (h : IsStronglyMixing T μ) :
    IsFiniteMeasure μ := h.1

/-- A strongly mixing transformation is measure-preserving. -/
lemma IsStronglyMixing.measurePreserving {T : X → X} {μ : Measure X} (h : IsStronglyMixing T μ) :
    MeasurePreserving T μ μ := h.2.1

/-- Asymptotic independence of measurable sets under iterates of a strongly mixing
transformation. -/
lemma IsStronglyMixing.tendsto_measureReal_inter {T : X → X} {μ : Measure X}
    (h : IsStronglyMixing T μ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
      atTop (𝓝 (μ.real A * μ.real B)) :=
  h.2.2 hA hB

/-- A transformation `T : X → X` of a measurable space `X` equipped with a measure `μ` is
**weakly mixing** if `μ` is a finite measure, `T` preserves `μ`, and for all measurable sets
`A, B ⊆ X`, the Cesàro averages
`n⁻¹ * ∑ k ∈ Finset.range n, |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|`
converge to `0` as `n → ∞`. -/
def IsWeaklyMixing (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
    ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
        atTop (𝓝 0)

/-- Definitional equality unfolding `MeasureTheory.IsWeaklyMixing`. -/
lemma isWeaklyMixing_def (T : X → X) (μ : Measure X) :
    IsWeaklyMixing T μ =
      (IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
            atTop (𝓝 0)) := by rfl

/-- Logical characterization of `MeasureTheory.IsWeaklyMixing`. -/
@[simp, grind =]
lemma isWeaklyMixing_iff {T : X → X} {μ : Measure X} :
    IsWeaklyMixing T μ ↔
      IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
            atTop (𝓝 0) := by rfl

/-- A measure admitting a weakly mixing transformation is finite. -/
lemma IsWeaklyMixing.isFiniteMeasure {T : X → X} {μ : Measure X} (h : IsWeaklyMixing T μ) :
    IsFiniteMeasure μ := h.1

/-- A weakly mixing transformation is measure-preserving. -/
lemma IsWeaklyMixing.measurePreserving {T : X → X} {μ : Measure X} (h : IsWeaklyMixing T μ) :
    MeasurePreserving T μ μ := h.2.1

/-- Cesàro asymptotic independence of measurable sets under iterates of a weakly mixing
transformation. -/
lemma IsWeaklyMixing.tendsto_cesaro_abs_sub {T : X → X} {μ : Measure X}
    (h : IsWeaklyMixing T μ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
      atTop (𝓝 0) :=
  h.2.2 hA hB

end Defs

section FiniteDefs

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

/-- On a finite measure space, `T` is strongly mixing if and only if `T` preserves `μ` and
`μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ → μ.real A * μ.real B` for all measurable sets `A` and
`B`. -/
lemma isStronglyMixing_iff_of_isFiniteMeasure : IsStronglyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
            atTop (𝓝 (μ.real A * μ.real B)) :=
  ⟨fun h ↦ ⟨h.measurePreserving, fun _ _ hA hB ↦ h.tendsto_measureReal_inter hA hB⟩,
    fun ⟨hT, hmix⟩ ↦ ⟨‹IsFiniteMeasure μ›, hT, hmix⟩⟩

/-- On a finite measure space, `T` is weakly mixing if and only if `T` preserves `μ` and
`n⁻¹ * ∑ k ∈ Finset.range n, |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|`
converges to `0` for all measurable sets `A` and `B`. -/
lemma isWeaklyMixing_iff_of_isFiniteMeasure : IsWeaklyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
            atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.measurePreserving, fun _ _ hA hB ↦ h.tendsto_cesaro_abs_sub hA hB⟩,
    fun ⟨hT, hmix⟩ ↦ ⟨‹IsFiniteMeasure μ›, hT, hmix⟩⟩

end FiniteDefs

section ProbDefs

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- On a probability space, `T` is strongly mixing if and only if `T` preserves `μ` and
`μ.real (T^[n] ⁻¹' A ∩ B) → μ.real A * μ.real B` for all measurable sets `A` and `B`. -/
lemma isStronglyMixing_prob_iff : IsStronglyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B))
            atTop (𝓝 (μ.real A * μ.real B)) := by
  simp only [isStronglyMixing_iff_of_isFiniteMeasure, probReal_univ, mul_one]

/-- On a probability space, `T` is weakly mixing if and only if `T` preserves `μ` and
`n⁻¹ * ∑ k ∈ Finset.range n, |μ.real (T^[k] ⁻¹' A ∩ B) - μ.real A * μ.real B| → 0` for all
measurable sets `A` and `B`. -/
lemma isWeaklyMixing_prob_iff : IsWeaklyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |μ.real (T^[k] ⁻¹' A ∩ B) - μ.real A * μ.real B|)
            atTop (𝓝 0) := by
  simp only [isWeaklyMixing_iff_of_isFiniteMeasure, probReal_univ, mul_one]

end ProbDefs

/-! ### 2. Implication hierarchy and factor invariance -/

private lemma tendsto_cesaro_abs_sub_zero_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.range N, |u k - L|
  have hS_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * S) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const S
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hS_tendsto (ε / 2) (half_pos hε)
  refine ⟨max (max N M) 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hnM : M ≤ n := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn)
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L| :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsplit : ∑ k ∈ Finset.range n, |u k - L| = S + ∑ k ∈ Finset.Ico N n, |u k - L| := by
    rw [← Finset.sum_range_add_sum_Ico _ hnN]
  have htail : ∑ k ∈ Finset.Ico N n, |u k - L| ≤ n * (ε / 2) := by
    calc
      ∑ k ∈ Finset.Ico N n, |u k - L|
          ≤ ∑ _ ∈ Finset.Ico N n, (ε / 2) :=
            Finset.sum_le_sum fun k hk ↦ (Real.dist_eq (u k) L ▸ hN k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ (n : ℝ) * (ε / 2) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le n N)
  have hhead : (n : ℝ)⁻¹ * S < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM n hnM)
  calc
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |u k - L|
        ≤ (n : ℝ)⁻¹ * (S + n * (ε / 2)) := by rw [hsplit]; gcongr
    _ = (n : ℝ)⁻¹ * S + ε / 2 := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by gcongr
    _ = ε := add_halves ε

section Hierarchy

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Every strongly mixing transformation is weakly mixing. -/
theorem IsStronglyMixing.isWeaklyMixing (h : IsStronglyMixing T μ) : IsWeaklyMixing T μ :=
  ⟨h.isFiniteMeasure, h.measurePreserving, fun _ _ hA hB ↦
    tendsto_cesaro_abs_sub_zero_of_tendsto (h.tendsto_measureReal_inter hA hB)⟩

/-- Every weakly mixing transformation is ergodic. -/
theorem IsWeaklyMixing.ergodic (h : IsWeaklyMixing T μ) : Ergodic T μ := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  refine Ergodic.of_preimage_eq h.measurePreserving fun A hA hinv ↦ ?_
  have hces := h.tendsto_cesaro_abs_sub hA hA.compl
  have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      |μ.real (T^[k] ⁻¹' A ∩ Aᶜ) * μ.real Set.univ - μ.real A * μ.real Aᶜ|) =ᶠ[atTop]
      fun _ ↦ |μ.real A * μ.real Aᶜ| := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hterm (k : ℕ) :
        |μ.real (T^[k] ⁻¹' A ∩ Aᶜ) * μ.real Set.univ - μ.real A * μ.real Aᶜ| =
          |μ.real A * μ.real Aᶜ| := by
      rw [IsFixedPt.preimage_iterate hinv k, inter_compl_self, measureReal_empty, zero_mul,
        zero_sub, abs_neg]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  have habs_zero : |μ.real A * μ.real Aᶜ| = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hces.congr' hev)
  rcases mul_eq_zero.mp (abs_eq_zero.mp habs_zero) with hA0 | hAc0
  · exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_iff.mpr (by simpa using (measureReal_eq_zero_iff).mp hA0)))
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr ((measureReal_eq_zero_iff).mp hAc0)))

/-- Every strongly mixing transformation is ergodic. -/
theorem IsStronglyMixing.ergodic (h : IsStronglyMixing T μ) : Ergodic T μ :=
  h.isWeaklyMixing.ergodic

end Hierarchy

section Factors

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → X} {S : Y → Y}
  {g : X → Y} {μ : Measure X} {ν : Measure Y}

private lemma MeasurePreserving.measureReal_preimage_semiconj_inter
    (hg : MeasurePreserving g μ ν) (hS : Measurable S) (h_comm : Semiconj g T S)
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    ν.real (S^[n] ⁻¹' A ∩ B) * ν.real Set.univ =
      μ.real (T^[n] ⁻¹' (g ⁻¹' A) ∩ g ⁻¹' B) * μ.real Set.univ := by
  have hmeas_inter : MeasurableSet (S^[n] ⁻¹' A ∩ B) := ((hS.iterate n) hA).inter hB
  have hpre_inter : g ⁻¹' (S^[n] ⁻¹' A ∩ B) = T^[n] ⁻¹' (g ⁻¹' A) ∩ g ⁻¹' B := by
    rw [preimage_inter, ← preimage_comp, ← (h_comm.iterate_right n).comp_eq, preimage_comp]
  rw [← hg.measureReal_preimage hmeas_inter.nullMeasurableSet, hpre_inter,
    ← hg.measureReal_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ]

/-- Strong mixing descends along a measure-preserving semiconjugacy onto a measurable factor. -/
theorem MeasurePreserving.isStronglyMixing_of_semiconj (hg : MeasurePreserving g μ ν)
    (hT : IsStronglyMixing T μ) (hS : Measurable S) (h_comm : Semiconj g T S) :
    IsStronglyMixing S ν := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  refine ⟨hg.isFiniteMeasure, hg.of_semiconj hT.measurePreserving h_comm hS, fun A B hA hB ↦ ?_⟩
  have hlim := hT.tendsto_measureReal_inter (hg.measurable hA) (hg.measurable hB)
  rw [hg.measureReal_preimage hA.nullMeasurableSet,
    hg.measureReal_preimage hB.nullMeasurableSet] at hlim
  exact hlim.congr fun n ↦ (hg.measureReal_preimage_semiconj_inter hS h_comm hA hB n).symm

/-- Weak mixing descends along a measure-preserving semiconjugacy onto a measurable factor. -/
theorem MeasurePreserving.isWeaklyMixing_of_semiconj (hg : MeasurePreserving g μ ν)
    (hT : IsWeaklyMixing T μ) (hS : Measurable S) (h_comm : Semiconj g T S) :
    IsWeaklyMixing S ν := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  refine ⟨hg.isFiniteMeasure, hg.of_semiconj hT.measurePreserving h_comm hS, fun A B hA hB ↦ ?_⟩
  have hlim := hT.tendsto_cesaro_abs_sub (hg.measurable hA) (hg.measurable hB)
  rw [hg.measureReal_preimage hA.nullMeasurableSet,
    hg.measureReal_preimage hB.nullMeasurableSet] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hg.measureReal_preimage_semiconj_inter hS h_comm hA hB k]

/-- Strong mixing is invariant under conjugation by a measure-preserving measurable equivalence. -/
theorem MeasurePreserving.isStronglyMixing_conjugate_iff {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) :
    IsStronglyMixing (e ∘ T ∘ e.symm) ν ↔ IsStronglyMixing T μ := by
  have hmp_iff : MeasurePreserving (e ∘ T ∘ e.symm) ν ν ↔ MeasurePreserving T μ μ := by
    rw [he.comp_left_iff, (he.symm e).comp_right_iff]
  refine ⟨fun h ↦ (he.symm e).isStronglyMixing_of_semiconj h
      (hmp_iff.mp h.measurePreserving).measurable fun y ↦ by simp,
    fun h ↦ he.isStronglyMixing_of_semiconj h
      ((e.measurable.comp h.measurePreserving.measurable).comp e.symm.measurable)
      fun x ↦ by simp⟩

/-- Weak mixing is invariant under conjugation by a measure-preserving measurable equivalence. -/
theorem MeasurePreserving.isWeaklyMixing_conjugate_iff {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) :
    IsWeaklyMixing (e ∘ T ∘ e.symm) ν ↔ IsWeaklyMixing T μ := by
  have hmp_iff : MeasurePreserving (e ∘ T ∘ e.symm) ν ν ↔ MeasurePreserving T μ μ := by
    rw [he.comp_left_iff, (he.symm e).comp_right_iff]
  refine ⟨fun h ↦ (he.symm e).isWeaklyMixing_of_semiconj h
      (hmp_iff.mp h.measurePreserving).measurable fun y ↦ by simp,
    fun h ↦ he.isWeaklyMixing_of_semiconj h
      ((e.measurable.comp h.measurePreserving.measurable).comp e.symm.measurable)
      fun x ↦ by simp⟩

end Factors

/-! ### 3. Generating set-semiring criteria and Koopman $L^2$ characterization -/

private lemma tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section SetSemiringCriteria

variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

private def mixingDefect (T : X → X) (μ : Measure X) (A B : Set X) (n : ℕ) : ℝ :=
  μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B

private lemma abs_mixingDefect_sub_le (hT : MeasurePreserving T μ μ)
    {A A' B B' : Set X} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (n : ℕ) :
    |mixingDefect T μ A B n - mixingDefect T μ A' B' n| ≤
      2 * (μ.real (A ∆ A') + μ.real (B ∆ B')) * μ.real Set.univ := by
  have hTn := hT.iterate n
  have h_inter_diff :
      |μ.real (T^[n] ⁻¹' A ∩ B) - μ.real (T^[n] ⁻¹' A' ∩ B')| ≤
        μ.real (A ∆ A') + μ.real (B ∆ B') := by
    have hsub : (T^[n] ⁻¹' A ∩ B) ∆ (T^[n] ⁻¹' A' ∩ B') ⊆ T^[n] ⁻¹' (A ∆ A') ∪ (B ∆ B') := by
      intro x hx
      simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hx ⊢
      grind
    calc
      |μ.real (T^[n] ⁻¹' A ∩ B) - μ.real (T^[n] ⁻¹' A' ∩ B')|
          ≤ μ.real ((T^[n] ⁻¹' A ∩ B) ∆ (T^[n] ⁻¹' A' ∩ B')) :=
            abs_measureReal_sub_le_measureReal_symmDiff
              ((hTn.measurable hA).inter hB).nullMeasurableSet
              ((hTn.measurable hA').inter hB').nullMeasurableSet
      _ ≤ μ.real (T^[n] ⁻¹' (A ∆ A')) + μ.real (B ∆ B') :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = μ.real (A ∆ A') + μ.real (B ∆ B') := by
            rw [hTn.measureReal_preimage (hA.symmDiff hA').nullMeasurableSet]
  have hA_diff : |μ.real A - μ.real A'| ≤ μ.real (A ∆ A') :=
    abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hA'.nullMeasurableSet
  have hB_diff : |μ.real B - μ.real B'| ≤ μ.real (B ∆ B') :=
    abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hB'.nullMeasurableSet
  have h_prod_diff :
      |μ.real A * μ.real B - μ.real A' * μ.real B'| ≤
        (μ.real (A ∆ A') + μ.real (B ∆ B')) * μ.real Set.univ := by
    have hsplit : μ.real A * μ.real B - μ.real A' * μ.real B' =
        (μ.real A - μ.real A') * μ.real B + μ.real A' * (μ.real B - μ.real B') := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    calc
      |μ.real A - μ.real A'| * μ.real B + μ.real A' * |μ.real B - μ.real B'|
          ≤ μ.real (A ∆ A') * μ.real Set.univ + μ.real Set.univ * μ.real (B ∆ B') :=
            add_le_add
              (mul_le_mul hA_diff (measureReal_mono (subset_univ B))
                measureReal_nonneg measureReal_nonneg)
              (mul_le_mul (measureReal_mono (subset_univ A')) hB_diff
                (abs_nonneg _) measureReal_nonneg)
      _ = (μ.real (A ∆ A') + μ.real (B ∆ B')) * μ.real Set.univ := by ring
  have hdef_split : mixingDefect T μ A B n - mixingDefect T μ A' B' n =
      (μ.real (T^[n] ⁻¹' A ∩ B) - μ.real (T^[n] ⁻¹' A' ∩ B')) * μ.real Set.univ -
        (μ.real A * μ.real B - μ.real A' * μ.real B') := by dsimp [mixingDefect]; ring
  rw [hdef_split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  linarith [mul_le_mul_of_nonneg_right h_inter_diff (measureReal_nonneg (μ := μ) (s := Set.univ))]

private lemma mixingDefect_supClosure_eq_sum {C : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hm : mX = MeasurableSpace.generateFrom C)
    {A' B' : Set X} (P : Finpartition A') (hPC : ↑P.parts ⊆ C)
    (Q : Finpartition B') (hQC : ↑Q.parts ⊆ C) (n : ℕ) :
    mixingDefect T μ A' B' n =
      ∑ p ∈ P.parts ×ˢ Q.parts, mixingDefect T μ p.1 p.2 n := by
  have hC_meas {s : Set X} (hs : s ∈ C) : MeasurableSet s :=
    hm ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hA'_eq : A' = ⋃ a ∈ P.parts, a := by
    simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion, id_eq] using P.sup_parts.symm
  have hB'_eq : B' = ⋃ b ∈ Q.parts, b := by
    simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion, id_eq] using Q.sup_parts.symm
  have hA'_real : μ.real A' = ∑ a ∈ P.parts, μ.real a :=
    (congrArg μ.real hA'_eq).trans
      (measureReal_biUnion_finset P.supIndep.pairwiseDisjoint fun a ha ↦ hC_meas (hPC ha))
  have hB'_real : μ.real B' = ∑ b ∈ Q.parts, μ.real b :=
    (congrArg μ.real hB'_eq).trans
      (measureReal_biUnion_finset Q.supIndep.pairwiseDisjoint fun b hb ↦ hC_meas (hQC hb))
  have hinter_eq : T^[n] ⁻¹' A' ∩ B' = ⋃ p ∈ P.parts ×ˢ Q.parts, (T^[n] ⁻¹' p.1 ∩ p.2) := by
    ext x
    have hxA : T^[n] x ∈ A' ↔ ∃ a ∈ P.parts, T^[n] x ∈ a := by
      simpa only [mem_iUnion, exists_prop] using Eq.to_iff (congrArg (T^[n] x ∈ ·) hA'_eq)
    have hxB : x ∈ B' ↔ ∃ b ∈ Q.parts, x ∈ b := by
      simpa only [mem_iUnion, exists_prop] using Eq.to_iff (congrArg (x ∈ ·) hB'_eq)
    simp only [mem_inter_iff, mem_preimage, hxA, hxB, mem_iUnion, Finset.mem_product, exists_prop,
      Prod.exists]
    tauto
  have hdisj : PairwiseDisjoint (↑(P.parts ×ˢ Q.parts) : Set (Set X × Set X))
      (fun p ↦ T^[n] ⁻¹' p.1 ∩ p.2) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    rcases ne_or_eq p.1 q.1 with h1 | h1
    · exact ((P.supIndep.pairwiseDisjoint hp.1 hq.1 h1).preimage (T^[n])).mono
        inter_subset_left inter_subset_left
    · exact (Q.supIndep.pairwiseDisjoint hp.2 hq.2 fun h2 ↦ hpq (Prod.ext h1 h2)).mono
        inter_subset_right inter_subset_right
  have hinter_real : μ.real (T^[n] ⁻¹' A' ∩ B') =
      ∑ p ∈ P.parts ×ˢ Q.parts, μ.real (T^[n] ⁻¹' p.1 ∩ p.2) :=
    (congrArg μ.real hinter_eq).trans (measureReal_biUnion_finset hdisj fun p hp ↦ by
      rw [Finset.mem_product] at hp
      exact ((hT.iterate n).measurable (hC_meas (hPC hp.1))).inter (hC_meas (hQC hp.2)))
  dsimp [mixingDefect]
  rw [hinter_real, Finset.sum_mul, hA'_real, hB'_real, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_sub_distrib]

private lemma exists_supClosure_approx_mixingDefect {C : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η) :
    ∃ A' ∈ supClosure C, ∃ B' ∈ supClosure C,
      ∀ n : ℕ, |mixingDefect T μ A B n - mixingDefect T μ A' B' n| < η := by
  let M : ℝ := 4 * μ.real Set.univ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := η / M
  have hδ : 0 < δ := div_pos hη hM
  obtain ⟨A', hA'C, hA'_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    hC hC_cov hm hA (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨B', hB'C, hB'_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    hC hC_cov hm hB (ENNReal.ofReal_pos.mpr hδ)
  have hA'_meas : MeasurableSet A' := hm ▸ measurableSet_generateFrom_of_mem_supClosure hA'C
  have hB'_meas : MeasurableSet B' := hm ▸ measurableSet_generateFrom_of_mem_supClosure hB'C
  have hA'_real : μ.real (A ∆ A') ≤ δ :=
    symmDiff_comm A A' ▸ ENNReal.toReal_le_of_le_ofReal hδ.le hA'_lt.le
  have hB'_real : μ.real (B ∆ B') ≤ δ :=
    symmDiff_comm B B' ▸ ENNReal.toReal_le_of_le_ofReal hδ.le hB'_lt.le
  refine ⟨A', hA'C, B', hB'C, fun n ↦ ?_⟩
  calc
    |mixingDefect T μ A B n - mixingDefect T μ A' B' n|
        ≤ 2 * (μ.real (A ∆ A') + μ.real (B ∆ B')) * μ.real Set.univ :=
          abs_mixingDefect_sub_le hT hA hA'_meas hB hB'_meas n
    _ ≤ 2 * (δ + δ) * μ.real Set.univ := by gcongr
    _ < M * δ := by dsimp [M]; nlinarith
    _ = η := mul_div_cancel₀ η hM.ne'

/-- **Generating set-semiring criterion for strong mixing.** If a measure-preserving transformation
`T` of a finite measure space `(X, μ)` satisfies the strong mixing limit on a generating
set-semiring `C` that covers `(X, μ)` up to a null set, then `T` is strongly mixing on `(X, μ)`. -/
theorem IsStronglyMixing.of_generateFrom_isSetSemiring {C : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C)
    (hmix : ∀ ⦃A B : Set X⦄, A ∈ C → B ∈ C →
      Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
        atTop (𝓝 (μ.real A * μ.real B))) :
    IsStronglyMixing T μ := by
  have hsup : ∀ ⦃A' B' : Set X⦄, A' ∈ supClosure C → B' ∈ supClosure C →
      Tendsto (mixingDefect T μ A' B') atTop (𝓝 0) := by
    intro A' B' hA' hB'
    obtain ⟨P, hPC⟩ := hC.mem_supClosure_iff.mp hA'
    obtain ⟨Q, hQC⟩ := hC.mem_supClosure_iff.mp hB'
    have hsum := tendsto_sum_zero_of_forall (P.parts ×ˢ Q.parts)
      (f := fun p n ↦ mixingDefect T μ p.1 p.2 n) fun p hp ↦ by
        rw [Finset.mem_product] at hp
        simpa only [mixingDefect, sub_self] using
          (hmix (hPC hp.1) (hQC hp.2)).sub_const (μ.real p.1 * μ.real p.2)
    exact hsum.congr fun n ↦ (mixingDefect_supClosure_eq_sum hT hm P hPC Q hQC n).symm
  refine ⟨‹IsFiniteMeasure μ›, hT, fun A B hA hB ↦ ?_⟩
  suffices hdef : Tendsto (mixingDefect T μ A B) atTop (𝓝 0) by
    have h := hdef.add_const (μ.real A * μ.real B)
    simpa only [mixingDefect, zero_add, sub_add_cancel] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A', hA'C, B', hB'C, herr⟩ :=
    exists_supClosure_approx_mixingDefect hT hC hC_cov hm hA hB (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsup hA'C hB'C) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' : |mixingDefect T μ A' B' n| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN n hn
  rw [Real.dist_eq, sub_zero]
  have htri := abs_add_le (mixingDefect T μ A B n - mixingDefect T μ A' B' n)
    (mixingDefect T μ A' B' n)
  rw [sub_add_cancel] at htri
  linarith [herr n]

/-- Characterization of strong mixing on a finite measure space via a generating set-semiring
covering `(X, μ)` modulo null sets. -/
theorem isStronglyMixing_iff_of_generateFrom_isSetSemiring {C : Set (Set X)} (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C) :
    IsStronglyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, A ∈ C → B ∈ C →
          Tendsto (fun n : ℕ ↦ μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
            atTop (𝓝 (μ.real A * μ.real B)) :=
  ⟨fun h ↦ ⟨h.measurePreserving, fun _ _ hA hB ↦
      h.tendsto_measureReal_inter
        (hm ▸ MeasurableSpace.measurableSet_generateFrom hA)
        (hm ▸ MeasurableSpace.measurableSet_generateFrom hB)⟩,
    fun ⟨hT, hmix⟩ ↦ IsStronglyMixing.of_generateFrom_isSetSemiring hT hC hC_cov hm hmix⟩

/-- **Generating set-semiring criterion for weak mixing.** If a measure-preserving transformation
`T` of a finite measure space `(X, μ)` satisfies the Cesàro weak mixing limit on a generating
set-semiring `C` that covers `(X, μ)` up to a null set, then `T` is weakly mixing on `(X, μ)`. -/
theorem IsWeaklyMixing.of_generateFrom_isSetSemiring {C : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C)
    (hmix : ∀ ⦃A B : Set X⦄, A ∈ C → B ∈ C →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
        atTop (𝓝 0)) :
    IsWeaklyMixing T μ := by
  have hsup : ∀ ⦃A' B' : Set X⦄, A' ∈ supClosure C → B' ∈ supClosure C →
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k|)
        atTop (𝓝 0) := by
    intro A' B' hA' hB'
    obtain ⟨P, hPC⟩ := hC.mem_supClosure_iff.mp hA'
    obtain ⟨Q, hQC⟩ := hC.mem_supClosure_iff.mp hB'
    have hupper (n : ℕ) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k| ≤
          ∑ p ∈ P.parts ×ˢ Q.parts,
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ p.1 p.2 k|) := by
      rw [← Finset.mul_sum, ← Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      rw [mixingDefect_supClosure_eq_sum hT hm P hPC Q hQC k]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_zero := tendsto_sum_zero_of_forall (P.parts ×ˢ Q.parts)
      (f := fun p n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ p.1 p.2 k|)
      fun p hp ↦ by
        rw [Finset.mem_product] at hp
        exact hmix (hPC hp.1) (hQC hp.2)
    exact squeeze_zero
      (fun n : ℕ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      hupper hsum_zero
  refine ⟨‹IsFiniteMeasure μ›, hT, fun A B hA hB ↦ ?_⟩
  change Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A B k|)
    atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A', hA'C, B', hB'C, herr⟩ :=
    exists_supClosure_approx_mixingDefect hT hC hC_cov hm hA hB (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsup hA'C hB'C) (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A B k| :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hces_A' : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k| < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hnN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsum_le : ∑ k ∈ Finset.range n, |mixingDefect T μ A B k| ≤
      n * (ε / 2) + ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k| := by
    have hterm_le : ∀ k ∈ Finset.range n,
        |mixingDefect T μ A B k| ≤ ε / 2 + |mixingDefect T μ A' B' k| := fun k _ ↦ by
      have htri := abs_add_le (mixingDefect T μ A B k - mixingDefect T μ A' B' k)
        (mixingDefect T μ A' B' k)
      rw [sub_add_cancel] at htri
      linarith [herr k]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum hterm_le
  calc
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A B k|
        ≤ (n : ℝ)⁻¹ * (n * (ε / 2) + ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k|) := by
          gcongr
    _ = ε / 2 + (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |mixingDefect T μ A' B' k| := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by gcongr
    _ = ε := add_halves ε

/-- Characterization of weak mixing on a finite measure space via a generating set-semiring covering
`(X, μ)` modulo null sets. -/
theorem isWeaklyMixing_iff_of_generateFrom_isSetSemiring {C : Set (Set X)} (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C) :
    IsWeaklyMixing T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A B : Set X⦄, A ∈ C → B ∈ C →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            |μ.real (T^[k] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|)
            atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.measurePreserving, fun _ _ hA hB ↦
      h.tendsto_cesaro_abs_sub
        (hm ▸ MeasurableSpace.measurableSet_generateFrom hA)
        (hm ▸ MeasurableSpace.measurableSet_generateFrom hB)⟩,
    fun ⟨hT, hmix⟩ ↦ IsWeaklyMixing.of_generateFrom_isSetSemiring hT hC hC_cov hm hmix⟩

end SetSemiringCriteria

section KoopmanL2

private lemma isClosed_setOf_tendsto_addMonoidHom {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℕ → E →+ ℝ) (L : E →+ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hΦ : ∀ n x, |Φ n x| ≤ K * ‖x‖) (hL : ∀ x, |L x| ≤ K * ‖x‖) :
    IsClosed {x : E | Tendsto (fun n ↦ Φ n x) atTop (𝓝 (L x))} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 2 * K + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_Φ : |Φ n x - Φ n y| ≤ K * ‖x - y‖ := by simpa only [map_sub] using hΦ n (x - y)
  have hdiff_L : |L x - L y| ≤ K * ‖x - y‖ := by simpa only [map_sub] using hL (x - y)
  have herr : |(Φ n x - L x) - (Φ n y - L y)| < ε / 2 := by
    have hsplit : (Φ n x - L x) - (Φ n y - L y) = (Φ n x - Φ n y) - (L x - L y) := by ring
    have htri := abs_sub (Φ n x - Φ n y) (L x - L y)
    have hM_mul : M * ‖x - y‖ < ε / 2 := by
      calc
        M * ‖x - y‖ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hy_dist hM
        _ = ε / 2 := mul_div_cancel₀ _ hM.ne'
    have h2K : 2 * K * ‖x - y‖ ≤ M * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    rw [hsplit]
    linarith
  have hyn : |Φ n y - L y| < ε / 2 := by simpa only [Real.dist_eq] using hN n hn
  rw [Real.dist_eq]
  have htri := abs_add_le ((Φ n x - L x) - (Φ n y - L y)) (Φ n y - L y)
  rw [sub_add_cancel] at htri
  linarith

private lemma tendsto_addMonoidHom_Lp_two_of_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (Φ : ℕ → Lp ℝ 2 μ →+ ℝ) (L : Lp ℝ 2 μ →+ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hΦ : ∀ n w, |Φ n w| ≤ K * ‖w‖) (hL : ∀ w, |L w| ≤ K * ‖w‖)
    (hind : ∀ (c : ℝ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞),
      Tendsto (fun n ↦ Φ n (indicatorConstLp 2 hA hμA c))
        atTop (𝓝 (L (indicatorConstLp 2 hA hμA c)))) :
    ∀ w : Lp ℝ 2 μ, Tendsto (fun n ↦ Φ n w) atTop (𝓝 (L w)) :=
  Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (motive := fun w ↦ Tendsto (fun n ↦ Φ n w) atTop (𝓝 (L w)))
    (fun c _ hA hμA ↦ by rw [Lp.simpleFunc.coe_indicatorConst]; exact hind c hA hμA.ne)
    (fun _ _ _ _ _ h₁ h₂ ↦ by simp only [map_add]; exact h₁.add h₂)
    (isClosed_setOf_tendsto_addMonoidHom Φ L hK hΦ hL)

section FiniteKoopman

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

private lemma compMeasurePreserving_indicatorConstLp (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : ℝ) :
    Lp.compMeasurePreserving T hT (indicatorConstLp 2 hA hμA c) =
      indicatorConstLp 2 (hT.measurable hA) (measure_ne_top μ (T ⁻¹' A)) c := by
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hμA c) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA) (c := c))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T ⁻¹' A)
    (hs := hT.measurable hA) (hμs := measure_ne_top μ (T ⁻¹' A)) (c := c)
  exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))

private lemma abs_integral_Lp_le_norm (w : Lp ℝ 2 μ) :
    |∫ x, w x ∂μ| ≤
      ‖indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)‖ * ‖w‖ := by
  have heq : ∫ x, w x ∂μ =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ), w⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
      Measure.restrict_univ]
  rw [heq]
  exact abs_real_inner_le_norm _ _

/-- **Koopman $L^2$ inner-product characterization of strong mixing on finite measure spaces.**
A measure-preserving transformation `T` of a finite measure space `(X, μ)` is strongly mixing if
and only if `⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ * μ.real Set.univ` converges to
`(∫ x, u x ∂μ) * (∫ x, v x ∂μ)` for all `u, v : Lp ℝ 2 μ`. -/
theorem MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp ℝ 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ * μ.real Set.univ)
          atTop (𝓝 ((∫ x, u x ∂μ) * (∫ x, v x ∂μ))) := by
  constructor
  · intro hmix
    let oneUniv : Lp ℝ 2 μ :=
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
    let intHom : Lp ℝ 2 μ →+ ℝ :=
      { toFun := fun w ↦ ∫ x, w x ∂μ
        map_zero' := by rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 μ), Pi.zero_def, integral_zero]
        map_add' := fun w₁ w₂ ↦ by
          rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
            integral_add' ((Lp.memLp w₁).integrable one_le_two)
              ((Lp.memLp w₂).integrable one_le_two)] }
    have hint_le (w : Lp ℝ 2 μ) : |intHom w| ≤ ‖oneUniv‖ * ‖w‖ := abs_integral_Lp_le_norm w
    have hstep1 : ∀ (a : ℝ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (v : Lp ℝ 2 μ),
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] (indicatorConstLp 2 hA hμA a), v⟫_ℝ *
              μ.real Set.univ)
          atTop (𝓝 (intHom (indicatorConstLp 2 hA hμA a) * intHom v)) := by
      intro a A hA hμA
      let u₀ : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA a
      let Φ : ℕ → Lp ℝ 2 μ →+ ℝ := fun n ↦
        { toFun := fun w ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u₀, w⟫_ℝ * μ.real Set.univ
          map_zero' := by simp
          map_add' := fun w₁ w₂ ↦ by rw [inner_add_right, add_mul] }
      let L : Lp ℝ 2 μ →+ ℝ :=
        { toFun := fun w ↦ intHom u₀ * intHom w
          map_zero' := by simp
          map_add' := fun w₁ w₂ ↦ by rw [map_add, mul_add] }
      refine tendsto_addMonoidHom_Lp_two_of_indicator Φ L
        (K := ‖u₀‖ * μ.real Set.univ + |intHom u₀| * ‖oneUniv‖) (by positivity)
        (fun n w ↦ ?_) (fun w ↦ ?_) (fun b B hB hμB ↦ ?_)
      · have hnorm : ‖(Lp.compMeasurePreserving T hT)^[n] u₀‖ = ‖u₀‖ := by
          rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
        have h1 : |Φ n w| ≤ (‖u₀‖ * μ.real Set.univ) * ‖w‖ := by
          dsimp [Φ]
          rw [abs_mul, abs_of_nonneg measureReal_nonneg,
            show (‖u₀‖ * μ.real Set.univ) * ‖w‖ = (‖u₀‖ * ‖w‖) * μ.real Set.univ by ring,
            ← hnorm]
          exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) measureReal_nonneg
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))) (norm_nonneg w))
      · have h1 : |L w| ≤ (|intHom u₀| * ‖oneUniv‖) * ‖w‖ := by
          dsimp [L]
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hint_le w) (abs_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg w))
      · have hterm (n : ℕ) : Φ n (indicatorConstLp 2 hB hμB b) =
            (a * b) * (μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ) := by
          dsimp [Φ, u₀]
          rw [Lp.compMeasurePreserving_iterate hT n,
            compMeasurePreserving_indicatorConstLp (hT.iterate n) hA hμA a,
            L2.inner_indicatorConstLp_indicatorConstLp
              ((hT.iterate n).measurable hA) hB _ hμB a b]
          simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
          ring
        have hlim_val : L (indicatorConstLp 2 hB hμB b) = (a * b) * (μ.real A * μ.real B) := by
          dsimp [L, intHom, u₀]
          rw [integral_indicatorConstLp hA hμA a, integral_indicatorConstLp hB hμB b]
          simp only [smul_eq_mul]
          ring
        simp_rw [hterm, hlim_val]
        exact (hmix.tendsto_measureReal_inter hA hB).const_mul (a * b)
    intro u v
    let Ψ : ℕ → Lp ℝ 2 μ →+ ℝ := fun n ↦
      { toFun := fun w ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] w, v⟫_ℝ * μ.real Set.univ
        map_zero' := by rw [Lp.compMeasurePreserving_iterate hT n]; simp
        map_add' := fun w₁ w₂ ↦ by
          rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_left, add_mul] }
    let M_lim : Lp ℝ 2 μ →+ ℝ :=
      { toFun := fun w ↦ intHom w * intHom v
        map_zero' := by simp
        map_add' := fun w₁ w₂ ↦ by rw [map_add, add_mul] }
    exact tendsto_addMonoidHom_Lp_two_of_indicator Ψ M_lim
      (K := ‖v‖ * μ.real Set.univ + ‖oneUniv‖ * |intHom v|) (by positivity)
      (fun n w ↦ by
        have hnorm : ‖(Lp.compMeasurePreserving T hT)^[n] w‖ = ‖w‖ := by
          rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
        have h1 : |Ψ n w| ≤ (‖v‖ * μ.real Set.univ) * ‖w‖ := by
          dsimp [Ψ]
          rw [abs_mul, abs_of_nonneg measureReal_nonneg,
            show (‖v‖ * μ.real Set.univ) * ‖w‖ = (‖w‖ * ‖v‖) * μ.real Set.univ by ring,
            ← hnorm]
          exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) measureReal_nonneg
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))) (norm_nonneg w)))
      (fun w ↦ by
        have h1 : |M_lim w| ≤ (‖oneUniv‖ * |intHom v|) * ‖w‖ := by
          dsimp [M_lim]
          rw [abs_mul, show (‖oneUniv‖ * |intHom v|) * ‖w‖ = (‖oneUniv‖ * ‖w‖) * |intHom v| by ring]
          exact mul_le_mul_of_nonneg_right (hint_le w) (abs_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg w)))
      (fun a _ hA hμA ↦ hstep1 a hA hμA v) u
  · intro hinner
    refine ⟨‹IsFiniteMeasure μ›, hT, fun A B hA hB ↦ ?_⟩
    let u : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
    let v : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ = μ.real (T^[n] ⁻¹' A ∩ B) := by
      dsimp [u, v]
      rw [Lp.compMeasurePreserving_iterate hT n,
        compMeasurePreserving_indicatorConstLp (hT.iterate n) hA (measure_ne_top μ A) 1,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ((hT.iterate n).measurable hA) hB]
    have hu_int : ∫ x, u x ∂μ = μ.real A := by
      simpa only [u, smul_eq_mul, mul_one] using
        integral_indicatorConstLp hA (measure_ne_top μ A) (1 : ℝ)
    have hv_int : ∫ x, v x ∂μ = μ.real B := by
      simpa only [v, smul_eq_mul, mul_one] using
        integral_indicatorConstLp hB (measure_ne_top μ B) (1 : ℝ)
    simpa only [hterm, hu_int, hv_int] using hinner u v

/-- **Koopman $L^2$ correlation characterization of strong mixing.** For a measure-preserving
transformation `T` of a finite measure space `(X, μ)`, `T` is strongly mixing if and only if
`(∫ x, f (T^[n] x) * g x ∂μ) * μ.real Set.univ` converges to `(∫ x, f x ∂μ) * (∫ x, g x ∂μ)` for
all square-integrable observables `f, g : X → ℝ`. -/
theorem MeasurePreserving.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ ⦃f g : X → ℝ⦄, MemLp f 2 μ → MemLp g 2 μ →
        Tendsto (fun n : ℕ ↦ (∫ x, f (T^[n] x) * g x ∂μ) * μ.real Set.univ)
          atTop (𝓝 ((∫ x, f x ∂μ) * (∫ x, g x ∂μ))) := by
  rw [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving]
  constructor
  · intro hinner f g hf hg
    have hint_f : ∫ x, (hf.toLp f) x ∂μ = ∫ x, f x ∂μ := integral_congr_ae hf.coeFn_toLp
    have hint_g : ∫ x, (hg.toLp g) x ∂μ = ∫ x, g x ∂μ := integral_congr_ae hg.coeFn_toLp
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] (hf.toLp f), hg.toLp g⟫_ℝ =
          ∫ x, f (T^[n] x) * g x ∂μ := by
      rw [L2.inner_def]
      have hiter_ae : ⇑((Lp.compMeasurePreserving T hT)^[n] (hf.toLp f)) =ᵐ[μ] f ∘ T^[n] :=
        (Lp.coeFn_iterate_compMeasurePreserving (hf.toLp f) hT n).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
      refine integral_congr_ae ?_
      filter_upwards [hiter_ae, hg.coeFn_toLp] with x hfx hgx
      simp only [RCLike.inner_apply, conj_trivial, hfx, hgx, Function.comp_apply, mul_comm]
    simpa only [hint_f, hint_g, hterm] using hinner (hf.toLp f) (hg.toLp g)
  · intro hint u v
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ = ∫ x, u (T^[n] x) * v x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_iterate_compMeasurePreserving u hT n] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, Function.comp_apply, mul_comm]
    simpa only [hterm] using hint (Lp.memLp u) (Lp.memLp v)

end FiniteKoopman

section ProbKoopman

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Koopman $L^2$ inner-product characterization of strong mixing on probability spaces.**
A measure-preserving transformation `T` of a probability space `(X, μ)` is strongly mixing if and
only if `⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ → (∫ x, u x ∂μ) * (∫ x, v x ∂μ)` for all
`u, v : Lp ℝ 2 μ`. -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_compMeasurePreserving
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp ℝ 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℝ)
          atTop (𝓝 ((∫ x, u x ∂μ) * (∫ x, v x ∂μ))) := by
  simp only [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving, probReal_univ, mul_one]

end ProbKoopman

end KoopmanL2

end MeasureTheory
