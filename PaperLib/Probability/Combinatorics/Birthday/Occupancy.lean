module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import PaperLib.Probability.Combinatorics.Birthday.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distinct Occupancy Count, Moments, and Half-Occupancy Concentration

This module develops the occupancy count `distinctCount` (the number of distinct values hit by a
random map `w : ι → κ`) under uniform sampling with replacement
`uniformOn (Set.univ : Set (ι → κ))` and under arbitrary i.i.d. uniform pushforwards.

For `k = Fintype.card ι` independent uniform draws from a nonempty finite set `κ` of size
`n = Fintype.card κ`, the occupancy indicators `X_j(w) = 1_{j ∈ image w}` are identically
distributed Bernoulli variables with hit probability `1 - (1 - 1 / n) ^ k` and pairwise nonpositive
covariance `(1 - 2 / n) ^ k - (1 - 1 / n) ^ (2 * k) ≤ 0`. Consequently, the exact mean is
`μ_{k,n} = n * (1 - (1 - 1 / n) ^ k)`, the variance is bounded above by the independent-sum bound
`n * (1 - (1 - 1 / n) ^ k) * (1 - 1 / n) ^ k ≤ n / 4`, and Chebyshev's inequality yields
quantitative concentration. At the half-occupancy sample size `k = ⌊n * log 2⌋₊` (for `n ≥ 2`), the
elementary mean bound `|μ_{k,n} - n / 2| ≤ 1` combines with `Var(D) ≤ n / 4` to show that
`ℙ(|D - n / 2| < 2 √n) ≥ 3 / 4` (and hence `ℙ(|D - n / 2| ≤ 2 √n) ≥ 3 / 4`).

## Main declarations

- `PaperLib.ProbabilityTheory.distinctCount`: number of distinct values attained by `w : ι → κ`,
  with `distinctCount_def`, `@[simp, grind =]` characterizations, `distinctCount_eq_ncard_range`,
  `distinctCount_le_card_domain`, `distinctCount_le_card_codomain`,
  `distinctCount_eq_card_domain_iff`, `distinctCount_eq_card_codomain_iff`,
  `distinctCount_comp_equiv`, `distinctCount_comp_injective`, and indicator sum decompositions
  (`distinctCount_eq_sum_indicator`, `distinctCount_cast_eq_sum_indicator`).
- `PaperLib.ProbabilityTheory.uniformOn_not_mem_image_univ_real`,
  `PaperLib.ProbabilityTheory.uniformOn_mem_image_univ_real`,
  `PaperLib.ProbabilityTheory.uniformOn_not_mem_image_univ_pair_eq`,
  `PaperLib.ProbabilityTheory.uniformOn_not_mem_image_univ_pair_real`,
  `PaperLib.ProbabilityTheory.uniformOn_mem_image_univ_pair_real`: exact single-bin and pairwise
  hit/miss probabilities under `uniformOn Set.univ`.
- `PaperLib.ProbabilityTheory.one_sub_two_div_pow_le_one_sub_inv_pow`: elementary
  negative-correlation inequality `(1 - 2 / n) ^ k ≤ (1 - 1 / n) ^ (2 * k)` for `2 ≤ n`.
- `PaperLib.ProbabilityTheory.integral_distinctCount_uniformOn`: exact expectation
  `∫ w, (distinctCount w : ℝ) ∂(uniformOn Set.univ) = n * (1 - (1 - 1 / n) ^ k)`.
- `PaperLib.ProbabilityTheory.variance_hitIndicator_uniformOn`,
  `PaperLib.ProbabilityTheory.covariance_hitIndicator_uniformOn`,
  `PaperLib.ProbabilityTheory.covariance_hitIndicator_nonpos`: exact Bernoulli variance, exact
  pairwise covariance, and nonpositivity of pairwise covariances for bin-hit indicators.
- `PaperLib.ProbabilityTheory.variance_distinctCount_uniformOn_eq`,
  `PaperLib.ProbabilityTheory.variance_distinctCount_uniformOn_le`,
  `PaperLib.ProbabilityTheory.variance_distinctCount_uniformOn_le_card_div_four`: exact variance
  identity and negative-association variance upper bounds `≤ n * (1 - q ^ k) * q ^ k ≤ n / 4`.
- `PaperLib.ProbabilityTheory.uniformOn_distinctCount_sub_mean_ge_le`,
  `PaperLib.ProbabilityTheory.one_sub_card_div_four_sq_le_uniformOn_distinctCount_sub_mean_lt`:
  Chebyshev deviation bounds around the exact mean.
- `PaperLib.ProbabilityTheory.one_le_floor_mul_log_two`,
  `PaperLib.ProbabilityTheory.two_le_floor_mul_log_two`,
  `PaperLib.ProbabilityTheory.half_le_floor_mul_log_two`,
  `PaperLib.ProbabilityTheory.floor_mul_log_two_lt`,
  `PaperLib.ProbabilityTheory.floor_mul_log_two_div_le_log_two`,
  `PaperLib.ProbabilityTheory.floor_mul_log_two_div_lt_three_fourths`,
  `PaperLib.ProbabilityTheory.abs_expectedDistinct_floor_mul_log_two_sub_half_le_one`: elementary
  bounds on `k = ⌊n * log 2⌋₊` and sharp mean approximation
  `|n * (1 - (1 - 1 / n) ^ k) - n / 2| ≤ 1` for all `2 ≤ n`.
- `PaperLib.ProbabilityTheory.three_fourths_le_uniformOn_distinctCount_sub_half_lt_of_card_eq`,
  `PaperLib.ProbabilityTheory.three_fourths_le_uniformOn_distinctCount_sub_half_le_of_card_eq`,
  `PaperLib.ProbabilityTheory.three_fourths_le_uniformOn_distinctCount_sub_half_le`: half-occupancy
  concentration `ℙ(|D - n / 2| ≤ 2 √n) ≥ 3 / 4` at `k = ⌊n * log 2⌋₊` for all `2 ≤ n`.
- `PaperLib.ProbabilityTheory.map_eq_uniformOn_univ_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.integral_distinctCount_of_map_eq_uniformOn`,
  `PaperLib.ProbabilityTheory.variance_distinctCount_of_map_eq_uniformOn_le_card_div_four`,
  `PaperLib.ProbabilityTheory.distinctCount_sub_mean_ge_le_of_map_eq_uniformOn`,
  `three_fourths_le_measureReal_distinctCount_sub_half_of_map_eq_uniformOn`,
  `three_fourths_le_measureReal_distinctCount_sub_half_of_iIndepFun`:
  pushforward and i.i.d. uniform-coordinate transfer theorems for general probability spaces.

## References

* John Haslegrave, *Lonely passengers: a short proof*, arXiv:2503.05363 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Distinct Occupancy Count -/

section DistinctCount

/-- The number of distinct values attained by a map `w : ι → κ` on a finite domain `ι`,
defined as the cardinality of the finite image `Finset.univ.image w`. -/
@[expose]
def distinctCount {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) : ℕ :=
  (Finset.univ.image w).card

/-- Definitional unfolding of `distinctCount`. -/
theorem distinctCount_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    distinctCount w = (Finset.univ.image w).card :=
  rfl

@[simp, grind =]
theorem distinctCount_of_isEmpty {ι κ : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq κ]
    (w : ι → κ) :
    distinctCount w = 0 := by
  simp [distinctCount_def]

@[simp]
theorem distinctCount_const {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq κ] (b : κ) :
    distinctCount (fun _ : ι ↦ b) = 1 := by
  rw [distinctCount_def]
  have himg : Finset.univ.image (fun _ : ι ↦ b) = {b} := by
    ext x
    simp [eq_comm]
  rw [himg, Finset.card_singleton]

@[simp, grind =]
theorem distinctCount_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    distinctCount w = 0 ↔ IsEmpty ι := by
  rw [distinctCount_def, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.univ_eq_empty_iff]

@[simp, grind =]
theorem distinctCount_pos_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    0 < distinctCount w ↔ Nonempty ι := by
  rw [distinctCount_def, Finset.card_pos, Finset.image_nonempty,
    Finset.univ_nonempty_iff]

/-- The distinct occupancy count equals the `Set.ncard` of `Set.range w`. -/
theorem distinctCount_eq_ncard_range {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    distinctCount w = (Set.range w).ncard := by
  rw [distinctCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- The number of distinct values attained by `w : ι → κ` is at most the cardinality of `ι`. -/
theorem distinctCount_le_card_domain {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    distinctCount w ≤ Fintype.card ι := by
  rw [distinctCount_def]
  exact Finset.card_image_le

/-- The number of distinct values attained by `w : ι → κ` is at most the cardinality of `κ`. -/
theorem distinctCount_le_card_codomain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ) :
    distinctCount w ≤ Fintype.card κ := by
  rw [distinctCount_def]
  exact Finset.card_le_univ _

/-- A map `w : ι → κ` attains `Fintype.card ι` distinct values if and only if it is injective. -/
theorem distinctCount_eq_card_domain_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ] (w : ι → κ) :
    distinctCount w = Fintype.card ι ↔ Function.Injective w := by
  rw [distinctCount_def, ← Finset.card_univ, Finset.card_image_iff]
  simp [Set.InjOn, Function.Injective]

/-- A map `w : ι → κ` attains `Fintype.card κ` distinct values if and only if it is surjective. -/
theorem distinctCount_eq_card_codomain_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ) :
    distinctCount w = Fintype.card κ ↔ Function.Surjective w := by
  rw [distinctCount_def, Finset.card_eq_iff_eq_univ]
  constructor
  · intro h y
    have hy : y ∈ Finset.univ.image w := by rw [h]; exact Finset.mem_univ y
    simpa using hy
  · intro h
    ext y
    simpa using h y

/-- Reindexing the domain of `w` by an equivalence preserves `distinctCount`. -/
theorem distinctCount_comp_equiv {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq κ]
    (w : ι → κ) (e : ι' ≃ ι) :
    distinctCount (w ∘ e) = distinctCount w := by
  rw [distinctCount_def, distinctCount_def]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact e.exists_congr_right (q := fun i ↦ w i = y)

/-- Postcomposing `w` with an injective map preserves `distinctCount`. -/
theorem distinctCount_comp_injective {ι κ κ' : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq κ']
    {f : κ → κ'} (hf : Function.Injective f) (w : ι → κ) :
    distinctCount (f ∘ w) = distinctCount w := by
  rw [distinctCount_def, distinctCount_def]
  have himg : Finset.univ.image (f ∘ w) = (Finset.univ.image w).image f := by
    ext y; simp
  rw [himg, Finset.card_image_of_injective _ hf]

/-- Indicator-sum decomposition of `distinctCount` in `ℕ`. -/
theorem distinctCount_eq_sum_indicator {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ) :
    distinctCount w = ∑ j : κ, if j ∈ Finset.univ.image w then 1 else 0 := by
  rw [distinctCount_def]
  simp only [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext j
  simp

/-- Indicator-sum decomposition of `(distinctCount w : ℝ)` in `ℝ`. -/
theorem distinctCount_cast_eq_sum_indicator {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ) :
    (distinctCount w : ℝ) = ∑ j : κ, if j ∈ Finset.univ.image w then (1 : ℝ) else 0 := by
  rw [distinctCount_eq_sum_indicator, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

end DistinctCount

noncomputable section

/-! ### Single-Bin and Pairwise Hit/Miss Probabilities -/

private theorem uniformOn_univ_eq_pi_local {ι κ : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    uniformOn (Set.univ : Set (ι → κ)) =
      Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) := by
  have hpi : (Set.univ : Set (ι → κ)) = Set.univ.pi (fun _ : ι ↦ (Set.univ : Set κ)) := by
    ext f; simp
  rw [hpi, uniformOn_pi]

private theorem one_sub_div_eq_nat_sub_div {n m : ℕ} (hn : m ≤ n) (hn0 : 0 < n) :
    ((n - m : ℕ) : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [Nat.cast_sub hn]
  field_simp [hne]

/-- Extended-real pairwise miss probability: for distinct values `j ≠ j'` in `κ`, the probability
that neither `j` nor `j'` appears in a uniform random map `ι → κ` equals
`((|κ| - 2) / |κ|) ^ |ι|`. -/
theorem uniformOn_not_mem_image_univ_pair_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {j j' : κ} (hjj' : j ≠ j') :
    uniformOn (Set.univ : Set (ι → κ))
        {w | j ∉ Finset.univ.image w ∧ j' ∉ Finset.univ.image w} =
      (((Fintype.card κ - 2 : ℕ) : ℝ≥0∞) / Fintype.card κ) ^ Fintype.card ι := by
  have hset :
      {w : ι → κ | j ∉ Finset.univ.image w ∧ j' ∉ Finset.univ.image w} =
        Set.univ.pi (fun _ : ι ↦ ({j, j'} : Set κ)ᶜ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
      Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩
  have hsingle :
      uniformOn (Set.univ : Set κ) ({j, j'} : Set κ)ᶜ =
        ((Fintype.card κ - 2 : ℕ) : ℝ≥0∞) / Fintype.card κ := by
    rw [uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_compl,
      Set.ncard_pair hjj', Nat.card_eq_fintype_card]
  rw [hset, uniformOn_univ_eq_pi_local, Measure.pi_pi]
  simp [hsingle]

section BinProbabilities

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Under `uniformOn Set.univ` on `ι → κ`, the probability that a given value `j : κ` does not
appear in the sample equals `(1 - 1 / |κ|) ^ |ι|`. -/
theorem uniformOn_not_mem_image_univ_real (j : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | j ∉ Finset.univ.image w} =
      (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  have hset : {w : ι → κ | j ∉ Finset.univ.image w} = (fixedMatchEvent ι j)ᶜ := by
    ext w
    simp [mem_fixedMatchEvent_iff]
  rw [Measure.real_def, hset, uniformOn_compl_fixedMatchEvent_toReal j]
  congr 1
  simpa using one_sub_div_eq_nat_sub_div (m := 1) (Fintype.card_pos) (Fintype.card_pos)

/-- Under `uniformOn Set.univ` on `ι → κ`, the probability that a given value `j : κ` appears in
the sample equals `1 - (1 - 1 / |κ|) ^ |ι|`. -/
theorem uniformOn_mem_image_univ_real (j : κ) :
    (uniformOn (Set.univ : Set (ι → κ))).real {w | j ∈ Finset.univ.image w} =
      1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  have hset : {w : ι → κ | j ∈ Finset.univ.image w} = fixedMatchEvent ι j := by
    ext w
    simp [mem_fixedMatchEvent_iff]
  rw [Measure.real_def, hset, uniformOn_fixedMatchEvent_toReal j]
  congr 2
  simpa using one_sub_div_eq_nat_sub_div (m := 1) (Fintype.card_pos) (Fintype.card_pos)

/-- Real-valued pairwise miss probability: for distinct values `j ≠ j'` in `κ`, the probability that
neither `j` nor `j'` appears in a uniform random map `ι → κ` equals `(1 - 2 / |κ|) ^ |ι|`. -/
theorem uniformOn_not_mem_image_univ_pair_real {j j' : κ} (hjj' : j ≠ j') :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | j ∉ Finset.univ.image w ∧ j' ∉ Finset.univ.image w} =
      (1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  have hcard : 2 ≤ Fintype.card κ := by
    have hsub : ({j, j'} : Finset κ).card ≤ Fintype.card κ := Finset.card_le_univ _
    rwa [Finset.card_pair hjj'] at hsub
  rw [Measure.real_def, uniformOn_not_mem_image_univ_pair_eq hjj', ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  simpa using one_sub_div_eq_nat_sub_div (m := 2) hcard Fintype.card_pos

/-- Real-valued pairwise hit probability: for distinct values `j ≠ j'` in `κ`, inclusion--exclusion
gives `ℙ(j, j' ∈ image w) = 1 - 2 * (1 - 1 / |κ|) ^ |ι| + (1 - 2 / |κ|) ^ |ι|`. -/
theorem uniformOn_mem_image_univ_pair_real {j j' : κ} (hjj' : j ≠ j') :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | j ∈ Finset.univ.image w ∧ j' ∈ Finset.univ.image w} =
      1 - 2 * (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι +
        (1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set A : Set (ι → κ) := {w | j ∉ Finset.univ.image w}
  set B : Set (ι → κ) := {w | j' ∉ Finset.univ.image w}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hcompl :
      {w : ι → κ | j ∈ Finset.univ.image w ∧ j' ∈ Finset.univ.image w} = (A ∪ B)ᶜ := by
    ext w; simp [A, B]
  have hinter : A ∩ B = {w : ι → κ | j ∉ Finset.univ.image w ∧ j' ∉ Finset.univ.image w} := by
    ext w; simp [A, B]
  rw [hcompl, probReal_compl_eq_one_sub (hA.union hB)]
  have hunion : μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := by
    have hadd := measureReal_union_add_inter (μ := μ) (s := A) hB
    linarith
  rw [hunion, hinter, uniformOn_not_mem_image_univ_real j, uniformOn_not_mem_image_univ_real j',
    uniformOn_not_mem_image_univ_pair_real hjj']
  ring

end BinProbabilities

/-! ### Exact Expectation, Negative Correlation, and Variance Bounds -/

/-- Elementary negative-correlation inequality: for every integer `n ≥ 2` and every `k : ℕ`,
`(1 - 2 / n) ^ k ≤ (1 - 1 / n) ^ (2 * k)`. -/
theorem one_sub_two_div_pow_le_one_sub_inv_pow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (1 - 2 / (n : ℝ)) ^ k ≤ (1 - 1 / (n : ℝ)) ^ (2 * k) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnonneg : 0 ≤ 1 - 2 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hnpos]
    exact hnR
  have hbase : 1 - 2 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ 2 := by
    have hsq : (1 - 1 / (n : ℝ)) ^ 2 = 1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 := by ring
    linarith [sq_nonneg (1 / (n : ℝ))]
  calc
    (1 - 2 / (n : ℝ)) ^ k ≤ ((1 - 1 / (n : ℝ)) ^ 2) ^ k :=
      pow_le_pow_left₀ hnonneg hbase k
    _ = (1 - 1 / (n : ℝ)) ^ (2 * k) := by rw [← pow_mul]

private theorem measurable_of_finite_pi {ι κ α : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α] (f : (ι → κ) → α) :
    Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem memLp_two_uniformOn {ι κ : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (f : (ι → κ) → ℝ) :
    MemLp f 2 (uniformOn (Set.univ : Set (ι → κ))) := by
  classical
  let _ : Fintype (ι → κ) := Fintype.ofFinite (ι → κ)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : ι → κ, ‖f w‖ ≤ C := by
    by_cases hne : (Finset.univ : Finset (ι → κ)).Nonempty
    · refine ⟨(Finset.univ.image (fun w : ι → κ ↦ ‖f w‖)).max' (hne.image _), fun w ↦ ?_⟩
      exact Finset.le_max' (Finset.univ.image (fun w : ι → κ ↦ ‖f w‖)) ‖f w‖
        (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    · exact ⟨0, fun w ↦ (hne ⟨w, Finset.mem_univ w⟩).elim⟩
  exact MemLp.of_bound (measurable_of_finite_pi f).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private theorem integrable_uniformOn {ι κ : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (f : (ι → κ) → ℝ) :
    Integrable f (uniformOn (Set.univ : Set (ι → κ))) :=
  (memLp_two_uniformOn f).integrable one_le_two

section Moments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

private theorem integral_hitIndicator_uniformOn (j : κ) :
    ∫ w : ι → κ, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
        ∂(uniformOn (Set.univ : Set (ι → κ))) =
      1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  have hfun :
      (fun w : ι → κ ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0) =
        Set.indicator {w : ι → κ | j ∈ Finset.univ.image w} (fun _ ↦ (1 : ℝ)) := by
    ext w; simp [Set.indicator]
  rw [hfun, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
    uniformOn_mem_image_univ_real j]

/-- Exact expectation of `distinctCount` under uniform sampling with replacement:
`𝔼[distinctCount] = |κ| * (1 - (1 - 1 / |κ|) ^ |ι|)`. -/
theorem integral_distinctCount_uniformOn :
    ∫ w : ι → κ, (distinctCount w : ℝ) ∂(uniformOn (Set.univ : Set (ι → κ))) =
      (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) := by
  have hdecomp :
      (fun w : ι → κ ↦ (distinctCount w : ℝ)) =
        fun w ↦ ∑ j : κ, if j ∈ Finset.univ.image w then (1 : ℝ) else 0 := by
    ext w
    exact distinctCount_cast_eq_sum_indicator w
  have hsum :
      ∫ w : ι → κ, ∑ j : κ, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (ι → κ))) =
        ∑ j : κ, ∫ w : ι → κ, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (ι → κ))) := by
    let μ := uniformOn (Set.univ : Set (ι → κ))
    have haux : ∀ s : Finset κ,
        ∫ w : ι → κ, ∑ j ∈ s, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0) ∂μ =
          ∑ j ∈ s, ∫ w : ι → κ, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0) ∂μ := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (integrable_uniformOn _) (integrable_uniformOn _), ih]
    exact haux Finset.univ
  rw [hdecomp, hsum]
  have hcongr :
      ∑ j : κ, ∫ w : ι → κ, (if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
          ∂(uniformOn (Set.univ : Set (ι → κ))) =
        ∑ _j : κ, (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) :=
    Finset.sum_congr rfl fun j _ ↦ integral_hitIndicator_uniformOn j
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact variance of a single bin-hit indicator under `uniformOn Set.univ`. -/
theorem variance_hitIndicator_uniformOn (j : κ) :
    variance (fun w : ι → κ ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
        (uniformOn (Set.univ : Set (ι → κ))) =
      (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
        (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  set X : (ι → κ) → ℝ := fun w ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0
  have hsq : X ^ 2 = X := by
    ext w
    simp only [Pi.pow_apply, X]
    split_ifs <;> norm_num
  rw [variance_eq_sub (memLp_two_uniformOn X), hsq, integral_hitIndicator_uniformOn j]
  ring

/-- Exact pairwise covariance of distinct bin-hit indicators under `uniformOn Set.univ`:
`Cov(X_j, X_{j'}) = (1 - 2 / |κ|) ^ |ι| - (1 - 1 / |κ|) ^ (2 * |ι|)` for `j ≠ j'`. -/
theorem covariance_hitIndicator_uniformOn {j j' : κ} (hjj' : j ≠ j') :
    covariance (fun w : ι → κ ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
        (fun w : ι → κ ↦ if j' ∈ Finset.univ.image w then (1 : ℝ) else 0)
        (uniformOn (Set.univ : Set (ι → κ))) =
      (1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
        (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι) := by
  set X : (ι → κ) → ℝ := fun w ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0
  set Y : (ι → κ) → ℝ := fun w ↦ if j' ∈ Finset.univ.image w then (1 : ℝ) else 0
  have hmul :
      X * Y =
        Set.indicator {w : ι → κ | j ∈ Finset.univ.image w ∧ j' ∈ Finset.univ.image w}
          (fun _ ↦ (1 : ℝ)) := by
    ext w
    simp only [Pi.mul_apply, X, Y, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [covariance_eq_sub (memLp_two_uniformOn X) (memLp_two_uniformOn Y), hmul,
    integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one,
    uniformOn_mem_image_univ_pair_real hjj', integral_hitIndicator_uniformOn j,
    integral_hitIndicator_uniformOn j']
  have hpow :
      (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι) =
        ((1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  ring

/-- Exact variance formula for `distinctCount` under `uniformOn Set.univ`, valid for all nonempty
finite `κ` and all finite `ι`. -/
theorem variance_distinctCount_uniformOn_eq :
    variance (fun w : ι → κ ↦ (distinctCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) =
      (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
          (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι +
        (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) *
          ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
            (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set X : κ → (ι → κ) → ℝ := fun j w ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0
  have hdecomp : (fun w : ι → κ ↦ (distinctCount w : ℝ)) = fun w ↦ ∑ j : κ, X j w := by
    ext w; exact distinctCount_cast_eq_sum_indicator w
  rw [hdecomp, variance_fun_sum (fun j ↦ memLp_two_uniformOn (X j))]
  have hsplit :
      ∀ j : κ,
        ∑ j' : κ, covariance (X j) (X j') μ =
          covariance (X j) (X j) μ +
            ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ := fun j ↦
    (Finset.add_sum_erase Finset.univ (fun j' ↦ covariance (X j) (X j') μ) (Finset.mem_univ j)).symm
  have hsum_split :
      ∑ j : κ, ∑ j' : κ, covariance (X j) (X j') μ =
        (∑ j : κ, covariance (X j) (X j) μ) +
          ∑ j : κ, ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit j
  rw [hsum_split]
  have hdiag :
      ∑ j : κ, covariance (X j) (X j) μ =
        (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
          (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
    have hterm : ∀ j : κ,
        covariance (X j) (X j) μ =
          (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
            (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := fun j ↦ by
      rw [covariance_self (memLp_two_uniformOn (X j)).aemeasurable,
        variance_hitIndicator_uniformOn j]
    have hcongr :
        ∑ j : κ, covariance (X j) (X j) μ =
          ∑ _j : κ, (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
            (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hoff :
      ∑ j : κ, ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ =
        (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) *
          ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
            (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) := by
    have hinner : ∀ j : κ,
        ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ =
          ((Fintype.card κ : ℝ) - 1) *
            ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
              (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) := by
      intro j
      have hcongr :
          ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ =
            ∑ _j' ∈ Finset.univ.erase j,
              ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
                (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) :=
        Finset.sum_congr rfl fun j' hj' ↦
          covariance_hitIndicator_uniformOn (Finset.ne_of_mem_erase hj').symm
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hcongr2 :
        ∑ j : κ, ∑ j' ∈ Finset.univ.erase j, covariance (X j) (X j') μ =
          ∑ _j : κ, ((Fintype.card κ : ℝ) - 1) *
            ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
              (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) :=
      Finset.sum_congr rfl fun j _ ↦ hinner j
    rw [hcongr2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [hdiag, hoff]

/-- Negative-correlation variance upper bound for `distinctCount`:
`Var(distinctCount) ≤ |κ| * (1 - q ^ |ι|) * q ^ |ι|` where `q = 1 - 1 / |κ|`. -/
theorem variance_distinctCount_uniformOn_le :
    variance (fun w : ι → κ ↦ (distinctCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) *
        (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  rw [variance_distinctCount_uniformOn_eq]
  have hoff_nonpos :
      (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) *
        ((1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
          (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι)) ≤ 0 := by
    by_cases hcard : 2 ≤ Fintype.card κ
    · have hκ0 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hcard
        nlinarith
      have hcov :
          (1 - 2 / (Fintype.card κ : ℝ)) ^ Fintype.card ι -
            (1 - 1 / (Fintype.card κ : ℝ)) ^ (2 * Fintype.card ι) ≤ 0 :=
        sub_nonpos.mpr (one_sub_two_div_pow_le_one_sub_inv_pow hcard (Fintype.card ι))
      exact mul_nonpos_of_nonneg_of_nonpos hκ0 hcov
    · have h1 : Fintype.card κ = 1 := by
        have := Fintype.card_pos (α := κ)
        omega
      simp [h1]
  linarith

/-- Unconditional variance upper bound for `distinctCount`: `Var(distinctCount) ≤ |κ| / 4`. -/
theorem variance_distinctCount_uniformOn_le_card_div_four :
    variance (fun w : ι → κ ↦ (distinctCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ))) ≤
      (Fintype.card κ : ℝ) / 4 := by
  set p : ℝ := (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι
  have hp : (1 - p) * p ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  calc
    variance (fun w : ι → κ ↦ (distinctCount w : ℝ)) (uniformOn (Set.univ : Set (ι → κ)))
        ≤ (Fintype.card κ : ℝ) * (1 - p) * p := variance_distinctCount_uniformOn_le
    _ = (Fintype.card κ : ℝ) * ((1 - p) * p) := by ring
    _ ≤ (Fintype.card κ : ℝ) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = (Fintype.card κ : ℝ) / 4 := by ring

/-! ### Chebyshev Deviation Bounds -/

/-- Chebyshev deviation bound for `distinctCount` around its exact mean under `uniformOn Set.univ`:
for any `t > 0`, `ℙ(|D - 𝔼[D]| ≥ t) ≤ |κ| / (4 * t ^ 2)`. -/
theorem uniformOn_distinctCount_sub_mean_ge_le {t : ℝ} (ht : 0 < t) :
    (uniformOn (Set.univ : Set (ι → κ))).real
        {w | t ≤ |(distinctCount w : ℝ) -
          (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|} ≤
      (Fintype.card κ : ℝ) / (4 * t ^ 2) := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set X : (ι → κ) → ℝ := fun w ↦ (distinctCount w : ℝ)
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) (memLp_two_uniformOn X) ht
  have hmean :
      μ[X] = (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) :=
    integral_distinctCount_uniformOn
  rw [hmean] at hcheb
  have hreal :
      μ.real {w | t ≤ |X w - (Fintype.card κ : ℝ) *
        (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|} ≤
        variance X μ / t ^ 2 := by
    rw [Measure.real_def]
    calc
      (μ {w | t ≤ |X w - (Fintype.card κ : ℝ) *
          (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|}).toReal
        ≤ (ENNReal.ofReal (variance X μ / t ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance X μ / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg t))
  calc
    μ.real {w | t ≤ |X w - (Fintype.card κ : ℝ) *
        (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|}
      ≤ variance X μ / t ^ 2 := hreal
    _ ≤ ((Fintype.card κ : ℝ) / 4) / t ^ 2 :=
        div_le_div_of_nonneg_right variance_distinctCount_uniformOn_le_card_div_four (sq_nonneg t)
    _ = (Fintype.card κ : ℝ) / (4 * t ^ 2) := by ring

/-- Complementary Chebyshev lower bound: for any `t > 0`,
`ℙ(|D - 𝔼[D]| < t) ≥ 1 - |κ| / (4 * t ^ 2)`. -/
theorem one_sub_card_div_four_sq_le_uniformOn_distinctCount_sub_mean_lt {t : ℝ} (ht : 0 < t) :
    1 - (Fintype.card κ : ℝ) / (4 * t ^ 2) ≤
      (uniformOn (Set.univ : Set (ι → κ))).real
        {w | |(distinctCount w : ℝ) -
          (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)| < t} := by
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set m : ℝ := (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)
  have hcompl :
      {w : ι → κ | |(distinctCount w : ℝ) - m| < t} =
        {w : ι → κ | t ≤ |(distinctCount w : ℝ) - m|}ᶜ := by
    ext w
    simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith [uniformOn_distinctCount_sub_mean_ge_le (ι := ι) (κ := κ) ht]

end Moments

/-- Distinct bin-hit indicators are nonpositively correlated under `uniformOn Set.univ`. -/
theorem covariance_hitIndicator_nonpos {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {j j' : κ} (hjj' : j ≠ j') :
    covariance (fun w : ι → κ ↦ if j ∈ Finset.univ.image w then (1 : ℝ) else 0)
        (fun w : ι → κ ↦ if j' ∈ Finset.univ.image w then (1 : ℝ) else 0)
        (uniformOn (Set.univ : Set (ι → κ))) ≤ 0 := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := ⟨j⟩
  rw [covariance_hitIndicator_uniformOn hjj', sub_nonpos]
  have hcard : 2 ≤ Fintype.card κ := by
    have hsub : ({j, j'} : Finset κ).card ≤ Fintype.card κ := Finset.card_le_univ _
    rwa [Finset.card_pair hjj'] at hsub
  exact one_sub_two_div_pow_le_one_sub_inv_pow hcard (Fintype.card ι)

/-! ### Half-Occupancy Sample Size `⌊n * log 2⌋₊` and Sharp Mean Bound -/

section HalfOccupancyAnalytic

/-- For every integer `n ≥ 2`, `1 ≤ ⌊n * log 2⌋₊`. -/
theorem one_le_floor_mul_log_two {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.floor ((n : ℝ) * Real.log 2) := by
  refine Nat.le_floor ?_
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- For every integer `n ≥ 3`, `2 ≤ ⌊n * log 2⌋₊`. -/
theorem two_le_floor_mul_log_two {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ Nat.floor ((n : ℝ) * Real.log 2) := by
  refine Nat.le_floor ?_
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- For every integer `n ≥ 2`, `n / 2 ≤ ⌊n * log 2⌋₊`. -/
theorem half_le_floor_mul_log_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 2 ≤ (Nat.floor ((n : ℝ) * Real.log 2) : ℝ) := by
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  by_cases h6 : 6 ≤ n
  · have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
    nlinarith [Nat.lt_floor_add_one ((n : ℝ) * Real.log 2)]
  · have haux : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log 2 → (n : ℝ) ≤ 2 * (m : ℝ) →
        (n : ℝ) / 2 ≤ (Nat.floor ((n : ℝ) * Real.log 2) : ℝ) := fun m hm1 hm2 ↦ by
      have hm : (m : ℝ) ≤ (Nat.floor ((n : ℝ) * Real.log 2) : ℝ) := by
        exact_mod_cast Nat.le_floor hm1
      linarith
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl | rfl
    · exact haux 1 (by norm_num; linarith) (by norm_num)
    · exact haux 2 (by norm_num; linarith) (by norm_num)
    · exact haux 2 (by norm_num; linarith) (by norm_num)
    · exact haux 3 (by norm_num; linarith) (by norm_num)

/-- For every positive integer `n ≥ 1`, `⌊n * log 2⌋₊ < n`. -/
theorem floor_mul_log_two_lt {n : ℕ} (hn : 1 ≤ n) :
    Nat.floor ((n : ℝ) * Real.log 2) < n := by
  refine Nat.floor_lt' (by omega) |>.mpr ?_
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  nlinarith

/-- For every positive integer `n ≥ 1`, `⌊n * log 2⌋₊ / n ≤ log 2`. -/
theorem floor_mul_log_two_div_le_log_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.floor ((n : ℝ) * Real.log 2) : ℝ) / (n : ℝ) ≤ Real.log 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * Real.log 2 :=
    mul_nonneg hnpos.le (Real.log_nonneg (by norm_num))
  rw [div_le_iff₀ hnpos]
  simpa [mul_comm] using Nat.floor_le hnonneg

/-- For every positive integer `n ≥ 1`, `⌊n * log 2⌋₊ / n < 3 / 4`. -/
theorem floor_mul_log_two_div_lt_three_fourths {n : ℕ} (hn : 1 ≤ n) :
    (Nat.floor ((n : ℝ) * Real.log 2) : ℝ) / (n : ℝ) < 3 / 4 := by
  have hlog : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  exact lt_of_le_of_lt (floor_mul_log_two_div_le_log_two hn) (by linarith)

/-- Sharp mean approximation at the half-occupancy sample size: for every integer `n ≥ 2` and
`k = ⌊n * log 2⌋₊`, the expected occupancy `n * (1 - (1 - 1 / n) ^ k)` lies within distance `1`
of `n / 2`. -/
theorem abs_expectedDistinct_floor_mul_log_two_sub_half_le_one {n : ℕ} (hn : 2 ≤ n) :
    |(n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ Nat.floor ((n : ℝ) * Real.log 2)) - (n : ℝ) / 2| ≤ 1 := by
  set x : ℝ := (n : ℝ)
  set k : ℕ := Nat.floor (x * Real.log 2)
  have hx2 : (2 : ℝ) ≤ x := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hnpos : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hk_le : (k : ℝ) ≤ x * Real.log 2 := Nat.floor_le (mul_nonneg hnpos.le hlog0)
  have hk_gt : x * Real.log 2 - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (x * Real.log 2)]
  have hratio : x / (2 * (x - 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hbase_pos : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := by rw [div_lt_one hnpos]; linarith
    linarith
  have hexp_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hupper_pow : (1 - 1 / x) ^ k ≤ (1 / 2) * (x / (x - 1)) := by
    have hstep1 : 1 - 1 / x ≤ Real.exp (-(1 / x)) := by
      linarith [Real.add_one_le_exp (-(1 / x))]
    have hstep2 : (1 - 1 / x) ^ k ≤ Real.exp (-(k : ℝ) / x) := by
      calc
        (1 - 1 / x) ^ k ≤ (Real.exp (-(1 / x))) ^ k :=
          pow_le_pow_left₀ hbase_pos.le hstep1 k
        _ = Real.exp ((k : ℝ) * (-(1 / x))) := (Real.exp_natCast_mul k _).symm
        _ = Real.exp (-(k : ℝ) / x) := by congr 1; ring
    have harg : -(k : ℝ) / x ≤ -Real.log 2 + 1 / x := by
      have hdiv : (x * Real.log 2 - 1) / x ≤ (k : ℝ) / x :=
        div_le_div_of_nonneg_right hk_gt.le hnpos.le
      have heq : (x * Real.log 2 - 1) / x = Real.log 2 - 1 / x := by
        field_simp [hnpos.ne']
      rw [heq] at hdiv
      rw [neg_div]
      linarith
    have hexp_inv : Real.exp (1 / x) ≤ x / (x - 1) := by
      have hinv := inv_anti₀ hbase_pos hstep1
      have hlhs : (Real.exp (-(1 / x)))⁻¹ = Real.exp (1 / x) := by
        rw [Real.exp_neg, inv_inv]
      have hrhs : (1 - 1 / x)⁻¹ = x / (x - 1) := by
        field_simp [hnpos.ne', hxm1.ne']
      rwa [hlhs, hrhs] at hinv
    calc
      (1 - 1 / x) ^ k ≤ Real.exp (-(k : ℝ) / x) := hstep2
      _ ≤ Real.exp (-Real.log 2 + 1 / x) := Real.exp_le_exp.mpr harg
      _ = Real.exp (-Real.log 2) * Real.exp (1 / x) := Real.exp_add _ _
      _ = (1 / 2) * Real.exp (1 / x) := by rw [hexp_log2]
      _ ≤ (1 / 2) * (x / (x - 1)) := by linarith
  have hlower_pow : 1 / 2 - Real.log 2 / (2 * (x - 1)) ≤ (1 - 1 / x) ^ k := by
    have hstep1 : x / (x - 1) ≤ Real.exp (1 / (x - 1)) := by
      have heq : 1 / (x - 1) + 1 = x / (x - 1) := by field_simp [hxm1.ne']; ring
      linarith [Real.add_one_le_exp (1 / (x - 1))]
    have hinv_step : Real.exp (-(1 / (x - 1))) ≤ 1 - 1 / x := by
      have hpos : 0 < x / (x - 1) := div_pos hnpos hxm1
      have hinv := inv_anti₀ hpos hstep1
      have hlhs : (Real.exp (1 / (x - 1)))⁻¹ = Real.exp (-(1 / (x - 1))) := by
        rw [Real.exp_neg]
      have hrhs : (x / (x - 1))⁻¹ = 1 - 1 / x := by
        field_simp [hnpos.ne', hxm1.ne']
      rwa [hlhs, hrhs] at hinv
    have hstep2 : Real.exp (-(k : ℝ) / (x - 1)) ≤ (1 - 1 / x) ^ k := by
      calc
        Real.exp (-(k : ℝ) / (x - 1))
            = Real.exp ((k : ℝ) * (-(1 / (x - 1)))) := by congr 1; ring
        _ = (Real.exp (-(1 / (x - 1)))) ^ k := Real.exp_natCast_mul k _
        _ ≤ (1 - 1 / x) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hinv_step k
    have harg : -Real.log 2 + -(Real.log 2 / (x - 1)) ≤ -(k : ℝ) / (x - 1) := by
      have heq : -Real.log 2 + -(Real.log 2 / (x - 1)) = -(x * Real.log 2) / (x - 1) := by
        field_simp [hxm1.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (neg_le_neg hk_le) hxm1.le
    have hlin : 1 - Real.log 2 / (x - 1) ≤ Real.exp (-(Real.log 2 / (x - 1))) := by
      linarith [Real.add_one_le_exp (-(Real.log 2 / (x - 1)))]
    calc
      1 / 2 - Real.log 2 / (2 * (x - 1))
          = (1 / 2) * (1 - Real.log 2 / (x - 1)) := by field_simp [hxm1.ne']
      _ ≤ (1 / 2) * Real.exp (-(Real.log 2 / (x - 1))) := by linarith
      _ = Real.exp (-Real.log 2) * Real.exp (-(Real.log 2 / (x - 1))) := by rw [hexp_log2]
      _ = Real.exp (-Real.log 2 + -(Real.log 2 / (x - 1))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(k : ℝ) / (x - 1)) := Real.exp_le_exp.mpr harg
      _ ≤ (1 - 1 / x) ^ k := hstep2
  rw [abs_le]
  constructor
  · have hdiff :
        x / 2 - x * (1 - (1 - 1 / x) ^ k) = x * ((1 - 1 / x) ^ k - 1 / 2) := by ring
    have hbd : x * ((1 - 1 / x) ^ k - 1 / 2) ≤ x / (2 * (x - 1)) := by
      have hmul : x * ((1 - 1 / x) ^ k - 1 / 2) ≤ x * ((1 / 2) * (x / (x - 1)) - 1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hnpos.le
      have hrew : x * ((1 / 2) * (x / (x - 1)) - 1 / 2) = x / (2 * (x - 1)) := by
        field_simp [hxm1.ne']; ring
      linarith
    linarith
  · have hdiff :
        x * (1 - (1 - 1 / x) ^ k) - x / 2 = x * (1 / 2 - (1 - 1 / x) ^ k) := by ring
    have hbd : x * (1 / 2 - (1 - 1 / x) ^ k) ≤ (x / (2 * (x - 1))) * Real.log 2 := by
      have hmul : x * (1 / 2 - (1 - 1 / x) ^ k) ≤ x * (Real.log 2 / (2 * (x - 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hnpos.le
      have hrew : x * (Real.log 2 / (2 * (x - 1))) = (x / (2 * (x - 1))) * Real.log 2 := by ring
      linarith
    have hprod : (x / (2 * (x - 1))) * Real.log 2 ≤ 1 := by
      calc
        (x / (2 * (x - 1))) * Real.log 2 ≤ 1 * Real.log 2 :=
          mul_le_mul_of_nonneg_right hratio hlog0
        _ = Real.log 2 := one_mul _
        _ ≤ 1 := hlog1
    linarith

end HalfOccupancyAnalytic

/-! ### Half-Occupancy Concentration Theorems -/

section HalfOccupancy

/-- Half-occupancy concentration (strict deviation) for any finite index type `ι` of cardinality
`⌊|κ| * log 2⌋₊` when `2 ≤ |κ|`: `ℙ(|D - |κ| / 2| < 2 √|κ|) ≥ 3 / 4`. -/
theorem three_fourths_le_uniformOn_distinctCount_sub_half_lt_of_card_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hκ : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card ι = Nat.floor ((Fintype.card κ : ℝ) * Real.log 2)) :
    (3 / 4 : ℝ) ≤
      (uniformOn (Set.univ : Set (ι → κ))).real
        {w | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| <
          2 * Real.sqrt (Fintype.card κ : ℝ)} := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  set μ := uniformOn (Set.univ : Set (ι → κ))
  set n : ℕ := Fintype.card κ
  set m : ℝ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ Fintype.card ι)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using Real.sqrt_le_sqrt this
  have hmean_bd : |m - (n : ℝ) / 2| ≤ 1 := by
    simpa [m, hcard] using abs_expectedDistinct_floor_mul_log_two_sub_half_le_one hκ
  have hsub :
      {w : ι → κ | |(distinctCount w : ℝ) - m| < Real.sqrt (n : ℝ)} ⊆
        {w : ι → κ | |(distinctCount w : ℝ) - (n : ℝ) / 2| < 2 * Real.sqrt (n : ℝ)} := by
    intro w hw
    have hw' : |(distinctCount w : ℝ) - m| < Real.sqrt (n : ℝ) := hw
    have htri :
        |(distinctCount w : ℝ) - (n : ℝ) / 2| ≤
          |(distinctCount w : ℝ) - m| + |m - (n : ℝ) / 2| := by
      have hrew : (distinctCount w : ℝ) - (n : ℝ) / 2 =
          ((distinctCount w : ℝ) - m) + (m - (n : ℝ) / 2) := by ring
      rw [hrew]
      exact abs_add_le _ _
    change |(distinctCount w : ℝ) - (n : ℝ) / 2| < 2 * Real.sqrt (n : ℝ)
    linarith
  have hcheb := one_sub_card_div_four_sq_le_uniformOn_distinctCount_sub_mean_lt
    (ι := ι) (κ := κ) hsqrt_pos
  have hdiv : (n : ℝ) / (4 * (Real.sqrt (n : ℝ)) ^ 2) = 1 / 4 := by
    rw [Real.sq_sqrt hnpos.le]
    field_simp [hnpos.ne']
  have hmono :
      μ.real {w | |(distinctCount w : ℝ) - m| < Real.sqrt (n : ℝ)} ≤
        μ.real {w | |(distinctCount w : ℝ) - (n : ℝ) / 2| < 2 * Real.sqrt (n : ℝ)} :=
    measureReal_mono hsub
  have h34 : (3 / 4 : ℝ) ≤ 1 - (n : ℝ) / (4 * (Real.sqrt (n : ℝ)) ^ 2) := by
    rw [hdiv]; norm_num
  exact h34.trans (hcheb.trans hmono)

/-- Half-occupancy concentration (non-strict deviation) for any finite index type `ι` of
cardinality `⌊|κ| * log 2⌋₊` when `2 ≤ |κ|`: `ℙ(|D - |κ| / 2| ≤ 2 √|κ|) ≥ 3 / 4`. -/
theorem three_fourths_le_uniformOn_distinctCount_sub_half_le_of_card_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hκ : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card ι = Nat.floor ((Fintype.card κ : ℝ) * Real.log 2)) :
    (3 / 4 : ℝ) ≤
      (uniformOn (Set.univ : Set (ι → κ))).real
        {w | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
          2 * Real.sqrt (Fintype.card κ : ℝ)} := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hsub :
      {w : ι → κ | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| <
          2 * Real.sqrt (Fintype.card κ : ℝ)} ⊆
        {w : ι → κ | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
          2 * Real.sqrt (Fintype.card κ : ℝ)} := by
    intro w hw
    exact le_of_lt (show |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| <
      2 * Real.sqrt (Fintype.card κ : ℝ) from hw)
  exact (three_fourths_le_uniformOn_distinctCount_sub_half_lt_of_card_eq hκ hcard).trans
    (measureReal_mono hsub)

/-- Half-occupancy concentration on the canonical index type `Fin ⌊|κ| * log 2⌋₊`: for every finite
type `κ` with `2 ≤ |κ|`, `ℙ(|D - |κ| / 2| ≤ 2 √|κ|) ≥ 3 / 4`. -/
theorem three_fourths_le_uniformOn_distinctCount_sub_half_le
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hκ : 2 ≤ Fintype.card κ) :
    (3 / 4 : ℝ) ≤
      (uniformOn (Set.univ : Set
        (Fin (Nat.floor ((Fintype.card κ : ℝ) * Real.log 2)) → κ))).real
        {w | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
          2 * Real.sqrt (Fintype.card κ : ℝ)} :=
  three_fourths_le_uniformOn_distinctCount_sub_half_le_of_card_eq hκ (Fintype.card_fin _)

end HalfOccupancy

/-! ### Pushforward and i.i.d. Uniform-Coordinate Transfer -/

section Pushforward

/-- Converse to coordinate independence: if `J : ι → Ω → κ` are mutually independent random
variables each distributed uniformly on `κ`, then the joint map `ω ↦ (fun l ↦ J l ω)` has law
`uniformOn (Set.univ : Set (ι → κ))`. -/
theorem map_eq_uniformOn_univ_of_iIndepFun {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {J : ι → Ω → κ}
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpi : (Set.univ : Set (ι → κ)) = Set.univ.pi (fun _ : ι ↦ (Set.univ : Set κ)) := by
    ext f; simp
  rw [hind.map_fun_eq_pi_map hmeas]
  simp_rw [hlaw]
  rw [hpi, uniformOn_pi]

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Transfer of the exact expectation of `distinctCount` to any random sample `J : ι → Ω → κ`
whose joint law is `uniformOn Set.univ`. -/
theorem integral_distinctCount_of_map_eq_uniformOn [Nonempty κ] [DecidableEq κ] {J : ι → Ω → κ}
    (hmeas : AEMeasurable (fun ω l ↦ J l ω) P)
    (hmap : P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ))) :
    ∫ ω, (distinctCount (fun l ↦ J l ω) : ℝ) ∂P =
      (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι) := by
  have hg : AEStronglyMeasurable (fun w : ι → κ ↦ (distinctCount w : ℝ))
      (P.map (fun ω l ↦ J l ω)) :=
    (measurable_of_finite_pi (fun w : ι → κ ↦ (distinctCount w : ℝ))).aestronglyMeasurable
  rw [← integral_map hmeas hg, hmap]
  exact integral_distinctCount_uniformOn

/-- Transfer of the `|κ| / 4` variance bound for `distinctCount` to any random sample
`J : ι → Ω → κ` whose joint law is `uniformOn Set.univ`. -/
theorem variance_distinctCount_of_map_eq_uniformOn_le_card_div_four [Nonempty κ] [DecidableEq κ]
    {J : ι → Ω → κ} (hmeas : AEMeasurable (fun ω l ↦ J l ω) P)
    (hmap : P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ))) :
    variance (fun ω ↦ (distinctCount (fun l ↦ J l ω) : ℝ)) P ≤ (Fintype.card κ : ℝ) / 4 := by
  set g : (ι → κ) → ℝ := fun w ↦ (distinctCount w : ℝ)
  have hg : AEStronglyMeasurable g (P.map (fun ω l ↦ J l ω)) :=
    (measurable_of_finite_pi g).aestronglyMeasurable
  have hg_comp : AEMeasurable (fun ω ↦ g (fun l ↦ J l ω)) P :=
    (measurable_of_finite_pi g).comp_aemeasurable hmeas
  have hvar :
      variance (fun ω ↦ g (fun l ↦ J l ω)) P = variance g (P.map (fun ω l ↦ J l ω)) := by
    rw [← covariance_self hg_comp, ← covariance_self hg.aemeasurable,
      covariance_map_fun hg hg hmeas]
  rw [hvar, hmap]
  exact variance_distinctCount_uniformOn_le_card_div_four

/-- Transfer of the Chebyshev deviation bound for `distinctCount` to any random sample
`J : ι → Ω → κ` whose joint law is `uniformOn Set.univ`. -/
theorem distinctCount_sub_mean_ge_le_of_map_eq_uniformOn [Nonempty κ] [DecidableEq κ]
    {J : ι → Ω → κ} (hmeas : AEMeasurable (fun ω l ↦ J l ω) P)
    (hmap : P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ)))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |(distinctCount (fun l ↦ J l ω) : ℝ) -
        (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|} ≤
      (Fintype.card κ : ℝ) / (4 * t ^ 2) := by
  set S : Set (ι → κ) :=
    {w | t ≤ |(distinctCount w : ℝ) -
      (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|}
  have hpre :
      {ω : Ω | t ≤ |(distinctCount (fun l ↦ J l ω) : ℝ) -
        (Fintype.card κ : ℝ) * (1 - (1 - 1 / (Fintype.card κ : ℝ)) ^ Fintype.card ι)|} =
        (fun ω l ↦ J l ω) ⁻¹' S := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hmeas (Set.toFinite S).measurableSet,
    hmap, ← Measure.real_def]
  exact uniformOn_distinctCount_sub_mean_ge_le ht

/-- Transfer of the half-occupancy concentration theorem to any random sample `J : ι → Ω → κ`
whose joint law is `uniformOn Set.univ`. -/
theorem three_fourths_le_measureReal_distinctCount_sub_half_of_map_eq_uniformOn
    [DecidableEq κ] {J : ι → Ω → κ}
    (hκ : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card ι = Nat.floor ((Fintype.card κ : ℝ) * Real.log 2))
    (hmeas : AEMeasurable (fun ω l ↦ J l ω) P)
    (hmap : P.map (fun ω l ↦ J l ω) = uniformOn (Set.univ : Set (ι → κ))) :
    (3 / 4 : ℝ) ≤
      P.real {ω | |(distinctCount (fun l ↦ J l ω) : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
        2 * Real.sqrt (Fintype.card κ : ℝ)} := by
  set S : Set (ι → κ) :=
    {w | |(distinctCount w : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
      2 * Real.sqrt (Fintype.card κ : ℝ)}
  have hpre :
      {ω : Ω | |(distinctCount (fun l ↦ J l ω) : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
        2 * Real.sqrt (Fintype.card κ : ℝ)} = (fun ω l ↦ J l ω) ⁻¹' S := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hmeas (Set.toFinite S).measurableSet,
    hmap, ← Measure.real_def]
  exact three_fourths_le_uniformOn_distinctCount_sub_half_le_of_card_eq hκ hcard

/-- Half-occupancy concentration for mutually independent uniformly distributed random variables
`J : ι → Ω → κ` on any probability space `(Ω, P)` when `2 ≤ |κ|` and `|ι| = ⌊|κ| * log 2⌋₊`. -/
theorem three_fourths_le_measureReal_distinctCount_sub_half_of_iIndepFun
    [DecidableEq κ] {J : ι → Ω → κ}
    (hκ : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card ι = Nat.floor ((Fintype.card κ : ℝ) * Real.log 2))
    (hmeas : ∀ l : ι, AEMeasurable (J l) P) (hind : iIndepFun J P)
    (hlaw : ∀ l : ι, P.map (J l) = uniformOn (Set.univ : Set κ)) :
    (3 / 4 : ℝ) ≤
      P.real {ω | |(distinctCount (fun l ↦ J l ω) : ℝ) - (Fintype.card κ : ℝ) / 2| ≤
        2 * Real.sqrt (Fintype.card κ : ℝ)} :=
  three_fourths_le_measureReal_distinctCount_sub_half_of_map_eq_uniformOn hκ hcard
    (AEMeasurable.of_eval hmeas) (map_eq_uniformOn_univ_of_iIndepFun hmeas hind hlaw)

end Pushforward

/-! ### Non-Vacuity and Concrete Moment Witnesses -/

section Witnesses

/-- Concrete `distinctCount` witnesses on the nontrivial carrier `Fin 2 → Fin 2`: the constant map
attains `1` distinct value while the identity map attains `2`. -/
private theorem witness_distinctCount_fin2 :
    distinctCount (fun _ : Fin 2 ↦ (0 : Fin 2)) = 1 ∧
      distinctCount (id : Fin 2 → Fin 2) = 2 := by
  constructor
  · exact distinctCount_const (0 : Fin 2)
  · have h := (distinctCount_eq_card_domain_iff (id : Fin 2 → Fin 2)).mpr Function.injective_id
    simpa [Fintype.card_fin] using h

/-- Concrete exact-moment witnesses on `Fin 2 → Fin 2`: expectation is `3 / 2`, pairwise covariance
is strictly negative (`-1 / 16`), and variance is `1 / 4` (strictly below both `3 / 8` and
`2 / 4 = 1 / 2`). -/
private theorem witness_moments_fin2_fin2 :
    ∫ w : Fin 2 → Fin 2, (distinctCount w : ℝ) ∂(uniformOn (Set.univ : Set (Fin 2 → Fin 2))) =
        3 / 2 ∧
      covariance (fun w : Fin 2 → Fin 2 ↦ if (0 : Fin 2) ∈ Finset.univ.image w then (1 : ℝ) else 0)
          (fun w : Fin 2 → Fin 2 ↦ if (1 : Fin 2) ∈ Finset.univ.image w then (1 : ℝ) else 0)
          (uniformOn (Set.univ : Set (Fin 2 → Fin 2))) = -(1 / 16) ∧
      variance (fun w : Fin 2 → Fin 2 ↦ (distinctCount w : ℝ))
          (uniformOn (Set.univ : Set (Fin 2 → Fin 2))) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_distinctCount_uniformOn]
    norm_num [Fintype.card_fin]
  · rw [covariance_hitIndicator_uniformOn (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [Fintype.card_fin]
  · rw [variance_distinctCount_uniformOn_eq]
    norm_num [Fintype.card_fin]

/-- Concrete half-occupancy witness on `Fin 2`: `⌊2 * log 2⌋₊ = 1`, the expected occupancy equals
`1` exactly, and the half-occupancy concentration bound holds with probability `≥ 3 / 4` (in fact
deterministically `1`). -/
private theorem witness_half_occupancy_fin2 :
    Nat.floor ((Fintype.card (Fin 2) : ℝ) * Real.log 2) = 1 ∧
      (3 / 4 : ℝ) ≤
        (uniformOn (Set.univ : Set
          (Fin (Nat.floor ((Fintype.card (Fin 2) : ℝ) * Real.log 2)) → Fin 2))).real
          {w | |(distinctCount w : ℝ) - (Fintype.card (Fin 2) : ℝ) / 2| ≤
            2 * Real.sqrt (Fintype.card (Fin 2) : ℝ)} := by
  refine ⟨?_, three_fourths_le_uniformOn_distinctCount_sub_half_le (by decide)⟩
  rw [Nat.floor_eq_iff (by positivity)]
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  simp only [Fintype.card_fin]
  constructor <;> norm_num <;> linarith

/-- Concrete half-occupancy witness on `Fin 3`: `⌊3 * log 2⌋₊ = 2`, the coordinate projections on
`Fin 2 → Fin 3` are i.i.d. uniform, and the i.i.d. transfer theorem gives probability `≥ 3 / 4`. -/
private theorem witness_half_occupancy_fin3 :
    Nat.floor ((Fintype.card (Fin 3) : ℝ) * Real.log 2) = 2 ∧
      (3 / 4 : ℝ) ≤
        (uniformOn (Set.univ : Set (Fin 2 → Fin 3))).real
          {w | |(distinctCount w : ℝ) - (Fintype.card (Fin 3) : ℝ) / 2| ≤
            2 * Real.sqrt (Fintype.card (Fin 3) : ℝ)} := by
  have hfloor : Nat.floor ((Fintype.card (Fin 3) : ℝ) * Real.log 2) = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    simp only [Fintype.card_fin]
    constructor <;> norm_num <;> linarith
  refine ⟨hfloor, ?_⟩
  exact three_fourths_le_measureReal_distinctCount_sub_half_of_iIndepFun
    (P := uniformOn (Set.univ : Set (Fin 2 → Fin 3)))
    (J := fun l w ↦ w l) (by decide) (by rw [Fintype.card_fin, hfloor])
    (fun l ↦ (measurable_pi_apply l).aemeasurable)
    iIndepFun_eval_uniformOn_univ
    (fun l ↦ map_eval_uniformOn_univ l)

end Witnesses

end

end PaperLib.ProbabilityTheory
