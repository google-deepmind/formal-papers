module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical and Distributional ROC Curves, Trapezoidal Integration, and Mann–Whitney AUC

Finite-sample and measure-theoretic Receiver Operating Characteristic (ROC) analysis and the Area
Under the ROC Curve (AUC) over arbitrary finite index types `[Fintype ι₁] [Fintype ι₂]` and Borel
measures on `ℝ`:

1. **Empirical threshold classifier rates** (`ProbabilityTheory.empiricalTpr`,
   `ProbabilityTheory.empiricalFpr`): threshold exceedance proportions, `[0, 1]` bounds, threshold
   antitonicity, score monotonicity, exact `= 1` / `= 0` boundary characterizations, strict-monotone
   and permutation invariance, and `Set.Ioi` tail identification with
   `TauCeti.Probability.empiricalMeasureOfFintype`.
2. **ROC comparison kernel and empirical Mann–Whitney–Wilcoxon AUC**
   (`ProbabilityTheory.rocIndicator`, `ProbabilityTheory.empiricalAuc`): tie-adjusted pairwise
   kernel (`1`, `1 / 2`, `0`), product-measure integrability, normalized pairwise AUC, `[0, 1]`
   bounds, swap complement (`empiricalAuc pos neg + empiricalAuc neg pos = 1`), chance self-AUC
   `1 / 2`, complete-separation characterizations (`= 1` and `= 0`), strict-monotone invariance,
   strict-antitone reflection, score monotonicity, and permutation invariance.
3. **Exact trapezoidal ROC area equivalence** (`ProbabilityTheory.trapezoidalRocArea`,
   `ProbabilityTheory.trapezoidalRocArea_eq_empiricalAuc`,
   `ProbabilityTheory.exists_trapezoidalRocArea_eq_empiricalAuc`): Fawcett's trapezoidal rule
   theorem equating the trapezoidal ROC polyline integral on any separating threshold grid with
   `empiricalAuc`, and unconditional existence of such a separating grid covering all scores.
4. **Distributional ROC-AUC** (`ProbabilityTheory.distributionalAuc`): product-measure expectation
   of `rocIndicator` under `P₁.prod P₀`, `[0, 1]` bounds, swap complement, self-AUC `1 / 2`,
   strict-inequality plus half-tie decomposition, strict-monotone pushforward invariance, and exact
   bridge `distributionalAuc_empiricalMeasureOfFintype` to `empiricalAuc`.
5. **Nontrivial concrete witnesses**: evaluations on `Fin 2` (separated, identical, reversed,
   overlapping, tied), trapezoidal grid evaluation, and Dirac distributional AUC witnesses.

## Main declarations

- `ProbabilityTheory.empiricalTpr`, `ProbabilityTheory.empiricalFpr`,
  `ProbabilityTheory.empiricalTpr_mem_Icc`, `ProbabilityTheory.empiricalFpr_mem_Icc`,
  `ProbabilityTheory.empiricalTpr_antitone`, `ProbabilityTheory.empiricalFpr_antitone`,
  `ProbabilityTheory.empiricalTpr_eq_one_iff`, `ProbabilityTheory.empiricalTpr_eq_zero_iff`,
  `ProbabilityTheory.empiricalFpr_eq_one_iff`, `ProbabilityTheory.empiricalFpr_eq_zero_iff`,
  `ProbabilityTheory.empiricalTpr_eq_measureReal_Ioi`,
  `ProbabilityTheory.empiricalFpr_eq_measureReal_Ioi`.
- `ProbabilityTheory.rocIndicator`, `ProbabilityTheory.rocIndicator_add_swap`,
  `ProbabilityTheory.rocIndicator_comp_strictMono`, `ProbabilityTheory.measurable_rocIndicator`,
  `ProbabilityTheory.integrable_rocIndicator`.
- `ProbabilityTheory.empiricalAuc`, `ProbabilityTheory.empiricalAuc_mem_Icc`,
  `ProbabilityTheory.empiricalAuc_add_swap`, `ProbabilityTheory.empiricalAuc_self`,
  `ProbabilityTheory.empiricalAuc_eq_one_iff`, `ProbabilityTheory.empiricalAuc_eq_zero_iff`,
  `ProbabilityTheory.empiricalAuc_comp_strictMono`,
  `ProbabilityTheory.empiricalAuc_comp_strictAnti`, `ProbabilityTheory.empiricalAuc_mono_pos`,
  `ProbabilityTheory.empiricalAuc_anti_neg`, `ProbabilityTheory.empiricalAuc_comp_equiv`.
- `ProbabilityTheory.trapezoidalRocArea`, `ProbabilityTheory.trapezoidalRocArea_eq_empiricalAuc`,
  `ProbabilityTheory.exists_trapezoidalRocArea_eq_empiricalAuc`.
- `ProbabilityTheory.distributionalAuc`, `ProbabilityTheory.distributionalAuc_mem_Icc`,
  `ProbabilityTheory.distributionalAuc_add_swap`, `ProbabilityTheory.distributionalAuc_self`,
  `ProbabilityTheory.distributionalAuc_eq_measureReal_lt_add_half_eq`,
  `ProbabilityTheory.distributionalAuc_map_strictMono`,
  `ProbabilityTheory.distributionalAuc_empiricalMeasureOfFintype`.

## References

* Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal
  AUC*, arXiv:2110.09651 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Empirical threshold classifier rates -/

section EmpiricalRates

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Empirical true positive rate (sensitivity) of a finite family of positive-class scores `pos`
at decision threshold `t`: the proportion of positive observations strictly exceeding `t`. -/
noncomputable def empiricalTpr (pos : ι₁ → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ t < pos i).card : ℝ) / (Fintype.card ι₁ : ℝ)

/-- Unfolding formula for `empiricalTpr`. -/
theorem empiricalTpr_def (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr pos t =
      ((Finset.univ.filter fun i ↦ t < pos i).card : ℝ) / (Fintype.card ι₁ : ℝ) :=
  rfl

/-- Empirical false positive rate (`1 - specificity`) of a finite family of negative-class scores
`neg` at decision threshold `t`: the proportion of negative observations strictly exceeding `t`. -/
noncomputable def empiricalFpr (neg : ι₂ → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun j ↦ t < neg j).card : ℝ) / (Fintype.card ι₂ : ℝ)

/-- Unfolding formula for `empiricalFpr`. -/
theorem empiricalFpr_def (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr neg t =
      ((Finset.univ.filter fun j ↦ t < neg j).card : ℝ) / (Fintype.card ι₂ : ℝ) :=
  rfl

/-- `empiricalFpr` and `empiricalTpr` compute the same threshold exceedance proportion. -/
theorem empiricalFpr_eq_empiricalTpr (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr neg t = empiricalTpr neg t :=
  rfl

/-- `empiricalTpr` is nonnegative. -/
theorem empiricalTpr_nonneg (pos : ι₁ → ℝ) (t : ℝ) : 0 ≤ empiricalTpr pos t := by
  rw [empiricalTpr_def]; positivity

/-- `empiricalTpr` is bounded above by `1`. -/
theorem empiricalTpr_le_one (pos : ι₁ → ℝ) (t : ℝ) : empiricalTpr pos t ≤ 1 := by
  rw [empiricalTpr_def]
  by_cases hcard : Fintype.card ι₁ = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    exact_mod_cast Finset.card_filter_le Finset.univ (fun i ↦ t < pos i)

/-- `empiricalTpr` takes values in `[0, 1]`. -/
theorem empiricalTpr_mem_Icc (pos : ι₁ → ℝ) (t : ℝ) : empiricalTpr pos t ∈ Set.Icc 0 1 :=
  ⟨empiricalTpr_nonneg pos t, empiricalTpr_le_one pos t⟩

/-- `empiricalTpr pos` is antitone (non-increasing) in the decision threshold `t`. -/
theorem empiricalTpr_antitone (pos : ι₁ → ℝ) : Antitone (empiricalTpr pos) := by
  intro t₁ t₂ ht
  rw [empiricalTpr_def, empiricalTpr_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt ht hi

/-- Pointwise larger positive-class scores yield a pointwise larger `empiricalTpr`. -/
theorem empiricalTpr_mono_scores {pos₁ pos₂ : ι₁ → ℝ} (h : ∀ i, pos₁ i ≤ pos₂ i) (t : ℝ) :
    empiricalTpr pos₁ t ≤ empiricalTpr pos₂ t := by
  rw [empiricalTpr_def, empiricalTpr_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi (h i)

/-- For a nonempty positive sample, `empiricalTpr pos t = 1` if and only if `t` lies strictly
below every positive score. -/
theorem empiricalTpr_eq_one_iff [Nonempty ι₁] (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr pos t = 1 ↔ ∀ i, t < pos i := by
  have hpos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  rw [empiricalTpr_def, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h i
    have hcard : (Finset.univ.filter fun k ↦ t < pos k).card = (Finset.univ : Finset ι₁).card := by
      rw [Finset.card_univ]; exact_mod_cast h
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    have hmem : i ∈ Finset.univ.filter fun k ↦ t < pos k := by rw [heq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    have heq : (Finset.univ.filter fun k ↦ t < pos k) = Finset.univ := by ext k; simp [h k]
    rw [heq, Finset.card_univ]

/-- `empiricalTpr pos t = 0` if and only if every positive score is at most `t`. -/
theorem empiricalTpr_eq_zero_iff (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr pos t = 0 ↔ ∀ i, pos i ≤ t := by
  rw [empiricalTpr_def]
  by_cases hcard : Fintype.card ι₁ = 0
  · have : IsEmpty ι₁ := Fintype.card_eq_zero_iff.mp hcard
    simp
  · rw [div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hcard), Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [not_lt]

/-- Applying a strictly increasing transformation simultaneously to scores and threshold leaves
`empiricalTpr` invariant. -/
theorem empiricalTpr_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr (f ∘ pos) (f t) = empiricalTpr pos t := by
  simp only [empiricalTpr_def, Function.comp_apply, hf.lt_iff_lt]

/-- Reindexing the positive sample by an equivalence leaves `empiricalTpr` invariant. -/
theorem empiricalTpr_comp_equiv {ι₁' : Type*} [Fintype ι₁'] (e : ι₁' ≃ ι₁)
    (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr (pos ∘ e) t = empiricalTpr pos t := by
  rw [empiricalTpr_def, empiricalTpr_def, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa only [Equiv.apply_symm_apply] using hj

/-- For a nonempty sample, `empiricalTpr pos t` equals the real measure of `(t, ∞)` under
`TauCeti.Probability.empiricalMeasureOfFintype pos`. -/
theorem empiricalTpr_eq_measureReal_Ioi [Nonempty ι₁] (pos : ι₁ → ℝ) (t : ℝ) :
    empiricalTpr pos t =
      (TauCeti.Probability.empiricalMeasureOfFintype pos : Measure ℝ).real (Set.Ioi t) := by
  rw [empiricalTpr_def, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Ioi,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 1
  rw [ENNReal.toReal_sum (fun i _ ↦ by by_cases h : t < pos i <;> simp [h]), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : t < pos i <;> simp [h]

/-- `empiricalFpr` is nonnegative. -/
theorem empiricalFpr_nonneg (neg : ι₂ → ℝ) (t : ℝ) : 0 ≤ empiricalFpr neg t :=
  empiricalTpr_nonneg neg t

/-- `empiricalFpr` is bounded above by `1`. -/
theorem empiricalFpr_le_one (neg : ι₂ → ℝ) (t : ℝ) : empiricalFpr neg t ≤ 1 :=
  empiricalTpr_le_one neg t

/-- `empiricalFpr` takes values in `[0, 1]`. -/
theorem empiricalFpr_mem_Icc (neg : ι₂ → ℝ) (t : ℝ) : empiricalFpr neg t ∈ Set.Icc 0 1 :=
  empiricalTpr_mem_Icc neg t

/-- `empiricalFpr neg` is antitone (non-increasing) in the decision threshold `t`. -/
theorem empiricalFpr_antitone (neg : ι₂ → ℝ) : Antitone (empiricalFpr neg) :=
  empiricalTpr_antitone neg

/-- Pointwise larger negative-class scores yield a pointwise larger `empiricalFpr`. -/
theorem empiricalFpr_mono_scores {neg₁ neg₂ : ι₂ → ℝ} (h : ∀ j, neg₁ j ≤ neg₂ j) (t : ℝ) :
    empiricalFpr neg₁ t ≤ empiricalFpr neg₂ t :=
  empiricalTpr_mono_scores h t

/-- For a nonempty negative sample, `empiricalFpr neg t = 1` if and only if `t` lies strictly
below every negative score. -/
theorem empiricalFpr_eq_one_iff [Nonempty ι₂] (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr neg t = 1 ↔ ∀ j, t < neg j :=
  empiricalTpr_eq_one_iff neg t

/-- `empiricalFpr neg t = 0` if and only if every negative score is at most `t`. -/
theorem empiricalFpr_eq_zero_iff (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr neg t = 0 ↔ ∀ j, neg j ≤ t :=
  empiricalTpr_eq_zero_iff neg t

/-- Applying a strictly increasing transformation simultaneously to negative scores and threshold
leaves `empiricalFpr` invariant. -/
theorem empiricalFpr_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr (f ∘ neg) (f t) = empiricalFpr neg t :=
  empiricalTpr_comp_strictMono hf neg t

/-- Reindexing the negative sample by an equivalence leaves `empiricalFpr` invariant. -/
theorem empiricalFpr_comp_equiv {ι₂' : Type*} [Fintype ι₂'] (e : ι₂' ≃ ι₂)
    (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr (neg ∘ e) t = empiricalFpr neg t :=
  empiricalTpr_comp_equiv e neg t

/-- For a nonempty sample, `empiricalFpr neg t` equals the real measure of `(t, ∞)` under
`TauCeti.Probability.empiricalMeasureOfFintype neg`. -/
theorem empiricalFpr_eq_measureReal_Ioi [Nonempty ι₂] (neg : ι₂ → ℝ) (t : ℝ) :
    empiricalFpr neg t =
      (TauCeti.Probability.empiricalMeasureOfFintype neg : Measure ℝ).real (Set.Ioi t) :=
  empiricalTpr_eq_measureReal_Ioi neg t

end EmpiricalRates

/-! ### Pairwise ROC comparison kernel -/

section RocIndicator

/-- Tie-adjusted pairwise ROC / Mann–Whitney comparison indicator: `1` when `y < x`, `1 / 2` when
`y = x`, and `0` when `x < y`. -/
noncomputable def rocIndicator (x y : ℝ) : ℝ :=
  if y < x then 1 else if y = x then 1 / 2 else 0

/-- Unfolding formula for `rocIndicator`. -/
theorem rocIndicator_def (x y : ℝ) :
    rocIndicator x y = if y < x then 1 else if y = x then 1 / 2 else 0 :=
  rfl

/-- `rocIndicator x y = 1` whenever `y < x`. -/
@[simp]
theorem rocIndicator_of_lt {x y : ℝ} (h : y < x) : rocIndicator x y = 1 := by
  simp [rocIndicator_def, h]

/-- `rocIndicator x x = 1 / 2` for tied scores. -/
@[simp]
theorem rocIndicator_self (x : ℝ) : rocIndicator x x = 1 / 2 := by
  simp [rocIndicator_def]

/-- `rocIndicator x y = 0` whenever `x < y`. -/
@[simp]
theorem rocIndicator_of_gt {x y : ℝ} (h : x < y) : rocIndicator x y = 0 := by
  simp [rocIndicator_def, not_lt.mpr h.le, ne_of_gt h]

/-- `rocIndicator` is nonnegative. -/
theorem rocIndicator_nonneg (x y : ℝ) : 0 ≤ rocIndicator x y := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [rocIndicator_of_lt h]; norm_num
  · rw [rocIndicator_self]; norm_num
  · rw [rocIndicator_of_gt h]

/-- `rocIndicator` is bounded above by `1`. -/
theorem rocIndicator_le_one (x y : ℝ) : rocIndicator x y ≤ 1 := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [rocIndicator_of_lt h]
  · rw [rocIndicator_self]; norm_num
  · rw [rocIndicator_of_gt h]; norm_num

/-- `rocIndicator` takes values in `[0, 1]`. -/
theorem rocIndicator_mem_Icc (x y : ℝ) : rocIndicator x y ∈ Set.Icc 0 1 :=
  ⟨rocIndicator_nonneg x y, rocIndicator_le_one x y⟩

/-- Complementary symmetry of `rocIndicator` under swapping arguments. -/
theorem rocIndicator_add_swap (x y : ℝ) : rocIndicator x y + rocIndicator y x = 1 := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [rocIndicator_of_lt h, rocIndicator_of_gt h]; norm_num
  · rw [rocIndicator_self]; norm_num
  · rw [rocIndicator_of_gt h, rocIndicator_of_lt h]; norm_num

/-- `rocIndicator` is invariant under strictly increasing transformations. -/
theorem rocIndicator_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x y : ℝ) :
    rocIndicator (f x) (f y) = rocIndicator x y := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [rocIndicator_of_lt (hf h), rocIndicator_of_lt h]
  · rw [rocIndicator_self, rocIndicator_self]
  · rw [rocIndicator_of_gt (hf h), rocIndicator_of_gt h]

/-- Strictly decreasing transformations replace `rocIndicator x y` with `1 - rocIndicator x y`. -/
theorem rocIndicator_comp_strictAnti {f : ℝ → ℝ} (hf : StrictAnti f) (x y : ℝ) :
    rocIndicator (f x) (f y) = 1 - rocIndicator x y := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [rocIndicator_of_gt (hf h), rocIndicator_of_lt h]; norm_num
  · rw [rocIndicator_self]; norm_num
  · rw [rocIndicator_of_lt (hf h), rocIndicator_of_gt h]; norm_num

/-- `rocIndicator` is monotone in its first (positive-score) argument. -/
theorem rocIndicator_mono_left {x₁ x₂ y : ℝ} (h : x₁ ≤ x₂) :
    rocIndicator x₁ y ≤ rocIndicator x₂ y := by
  rcases lt_trichotomy y x₁ with h₁ | rfl | h₁
  · rw [rocIndicator_of_lt h₁, rocIndicator_of_lt (lt_of_lt_of_le h₁ h)]
  · rw [rocIndicator_self]
    rcases lt_or_eq_of_le h with hlt | rfl
    · rw [rocIndicator_of_lt hlt]; norm_num
    · rw [rocIndicator_self]
  · rw [rocIndicator_of_gt h₁]; exact rocIndicator_nonneg x₂ y

/-- `rocIndicator` is antitone in its second (negative-score) argument. -/
theorem rocIndicator_anti_right {x y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    rocIndicator x y₂ ≤ rocIndicator x y₁ := by
  linarith [rocIndicator_add_swap x y₁, rocIndicator_add_swap x y₂,
    rocIndicator_mono_left (y := x) h]

/-- Characterization of `rocIndicator x y = 1`. -/
theorem rocIndicator_eq_one_iff {x y : ℝ} : rocIndicator x y = 1 ↔ y < x := by
  rcases lt_trichotomy y x with h | rfl | h
  · simp [h]
  · simp [rocIndicator_self]
  · simp [rocIndicator_of_gt h, not_lt.mpr h.le]

/-- Characterization of `rocIndicator x y = 0`. -/
theorem rocIndicator_eq_zero_iff {x y : ℝ} : rocIndicator x y = 0 ↔ x < y := by
  rcases lt_trichotomy y x with h | rfl | h
  · simp [rocIndicator_of_lt h, not_lt.mpr h.le]
  · simp [rocIndicator_self]
  · simp [h]

/-- Characterization of `rocIndicator x y = 1 / 2`. -/
theorem rocIndicator_eq_half_iff {x y : ℝ} : rocIndicator x y = 1 / 2 ↔ y = x := by
  rcases lt_trichotomy y x with h | rfl | h
  · simp [rocIndicator_of_lt h, ne_of_lt h]
  · simp [rocIndicator_self]
  · simp [rocIndicator_of_gt h, ne_of_gt h]

/-- Joint Borel measurability of `rocIndicator` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_rocIndicator : Measurable (fun p : ℝ × ℝ ↦ rocIndicator p.1 p.2) := by
  have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  change Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (1 : ℝ) else if p.2 = p.1 then 1 / 2 else 0)
  exact Measurable.ite hlt measurable_const (Measurable.ite heq measurable_const measurable_const)

/-- `rocIndicator` is integrable with respect to the product of any two finite Borel measures
on `ℝ`. -/
theorem integrable_rocIndicator (P₁ P₀ : Measure ℝ) [IsFiniteMeasure P₁] [IsFiniteMeasure P₀] :
    Integrable (fun p : ℝ × ℝ ↦ rocIndicator p.1 p.2) (P₁.prod P₀) := by
  refine Integrable.of_bound measurable_rocIndicator.aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (rocIndicator_nonneg p.1 p.2)]
  exact rocIndicator_le_one p.1 p.2

end RocIndicator

/-! ### Empirical Mann–Whitney–Wilcoxon AUC statistic -/

section EmpiricalAuc

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Empirical Mann–Whitney–Wilcoxon ROC-AUC statistic for finite positive-class scores `pos` and
negative-class scores `neg`: the average of `rocIndicator (pos i) (neg j)` over all pairs
`(i, j)`. -/
noncomputable def empiricalAuc (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : ℝ :=
  (∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos i) (neg j)) /
    ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))

/-- Unfolding formula for `empiricalAuc`. -/
theorem empiricalAuc_def (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc pos neg =
      (∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos i) (neg j)) /
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) :=
  rfl

/-- `empiricalAuc` is nonnegative. -/
theorem empiricalAuc_nonneg (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : 0 ≤ empiricalAuc pos neg := by
  rw [empiricalAuc_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    rocIndicator_nonneg _ _) (by positivity)

/-- `empiricalAuc` is bounded above by `1`. -/
theorem empiricalAuc_le_one (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) : empiricalAuc pos neg ≤ 1 := by
  rw [empiricalAuc_def]
  by_cases h1 : Fintype.card ι₁ = 0
  · simp [h1]
  · by_cases h2 : Fintype.card ι₂ = 0
    · simp [h2]
    · have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1))
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2))
      rw [div_le_one hpos]
      calc
        ∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos i) (neg j)
            ≤ ∑ _i : ι₁, ∑ _j : ι₂, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ rocIndicator_le_one _ _
        _ = (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- `empiricalAuc` takes values in `[0, 1]`. -/
theorem empiricalAuc_mem_Icc (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc pos neg ∈ Set.Icc 0 1 :=
  ⟨empiricalAuc_nonneg pos neg, empiricalAuc_le_one pos neg⟩

/-- Swapping the positive and negative score samples reflects `empiricalAuc` across `1 / 2`:
`empiricalAuc pos neg + empiricalAuc neg pos = 1`. -/
theorem empiricalAuc_add_swap [Nonempty ι₁] [Nonempty ι₂] (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc pos neg + empiricalAuc neg pos = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [empiricalAuc_def, empiricalAuc_def, mul_comm (Fintype.card ι₂ : ℝ) (Fintype.card ι₁ : ℝ),
    ← add_div, div_eq_one_iff_eq hpos.ne', Finset.sum_comm (s := (Finset.univ : Finset ι₂)),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, rocIndicator_add_swap, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Identical positive and negative score families achieve chance-level discrimination
`empiricalAuc x x = 1 / 2`. -/
theorem empiricalAuc_self [Nonempty ι₁] (x : ι₁ → ℝ) : empiricalAuc x x = 1 / 2 := by
  linarith [empiricalAuc_add_swap x x]

/-- For nonempty score families, `empiricalAuc pos neg = 1` if and only if every positive score
strictly exceeds every negative score (complete separation). -/
theorem empiricalAuc_eq_one_iff [Nonempty ι₁] [Nonempty ι₂] (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc pos neg = 1 ↔ ∀ i j, neg j < pos i := by
  have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [empiricalAuc_def, div_eq_one_iff_eq hpos.ne']
  have hcard : (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) = ∑ _i : ι₁, ∑ _j : ι₂, (1 : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  constructor
  · intro heq i j
    have hsum_eq :
        ∑ i' : ι₁, ∑ j' : ι₂, ((1 : ℝ) - rocIndicator (pos i') (neg j')) = 0 := by
      simp_rw [Finset.sum_sub_distrib, sub_eq_zero, heq]
    have houter :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sub_nonneg.mpr (rocIndicator_le_one _ _)).mp hsum_eq
        i (Finset.mem_univ i)
    have hinner :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        sub_nonneg.mpr (rocIndicator_le_one _ _)).mp houter j (Finset.mem_univ j)
    exact rocIndicator_eq_one_iff.mp (by linarith)
  · intro h
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rocIndicator_of_lt (h i j)

/-- For nonempty score families, `empiricalAuc pos neg = 0` if and only if every negative score
strictly exceeds every positive score. -/
theorem empiricalAuc_eq_zero_iff [Nonempty ι₁] [Nonempty ι₂] (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc pos neg = 0 ↔ ∀ i j, pos i < neg j := by
  have hswap := empiricalAuc_add_swap pos neg
  constructor
  · intro h0 i j
    exact (empiricalAuc_eq_one_iff neg pos).mp (by linarith) j i
  · intro h
    have h1 : empiricalAuc neg pos = 1 := (empiricalAuc_eq_one_iff neg pos).mpr fun j i ↦ h i j
    linarith

/-- Strictly increasing transformations of scores leave `empiricalAuc` invariant. -/
theorem empiricalAuc_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc (f ∘ pos) (f ∘ neg) = empiricalAuc pos neg := by
  simp only [empiricalAuc_def, Function.comp_apply, rocIndicator_comp_strictMono hf]

/-- Strictly decreasing transformations of scores reflect `empiricalAuc` to
`1 - empiricalAuc pos neg`. -/
theorem empiricalAuc_comp_strictAnti [Nonempty ι₁] [Nonempty ι₂] {f : ℝ → ℝ} (hf : StrictAnti f)
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc (f ∘ pos) (f ∘ neg) = 1 - empiricalAuc pos neg := by
  have hpos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [empiricalAuc_def, empiricalAuc_def]
  simp only [Function.comp_apply, rocIndicator_comp_strictAnti hf, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hpos.ne']

/-- Pointwise increasing the positive-class scores cannot decrease `empiricalAuc`. -/
theorem empiricalAuc_mono_pos {pos₁ pos₂ : ι₁ → ℝ} (h : ∀ i, pos₁ i ≤ pos₂ i) (neg : ι₂ → ℝ) :
    empiricalAuc pos₁ neg ≤ empiricalAuc pos₂ neg := by
  rw [empiricalAuc_def, empiricalAuc_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ rocIndicator_mono_left (h i))
    (by positivity)

/-- Pointwise increasing the negative-class scores cannot increase `empiricalAuc`. -/
theorem empiricalAuc_anti_neg (pos : ι₁ → ℝ) {neg₁ neg₂ : ι₂ → ℝ} (h : ∀ j, neg₁ j ≤ neg₂ j) :
    empiricalAuc pos neg₂ ≤ empiricalAuc pos neg₁ := by
  rw [empiricalAuc_def, empiricalAuc_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ rocIndicator_anti_right (h j))
    (by positivity)

/-- Reindexing either sample by an equivalence leaves `empiricalAuc` invariant. -/
theorem empiricalAuc_comp_equiv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    empiricalAuc (pos ∘ e₁) (neg ∘ e₂) = empiricalAuc pos neg := by
  rw [empiricalAuc_def, empiricalAuc_def, Fintype.card_congr e₁, Fintype.card_congr e₂]
  congr 1
  calc
    ∑ i' : ι₁', ∑ j' : ι₂', rocIndicator (pos (e₁ i')) (neg (e₂ j'))
        = ∑ i' : ι₁', ∑ j : ι₂, rocIndicator (pos (e₁ i')) (neg j) :=
      Finset.sum_congr rfl fun i' _ ↦
        Equiv.sum_comp e₂ (fun j ↦ rocIndicator (pos (e₁ i')) (neg j))
    _ = ∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos i) (neg j) :=
      Equiv.sum_comp e₁ (fun i ↦ ∑ j : ι₂, rocIndicator (pos i) (neg j))

end EmpiricalAuc

/-! ### Exact trapezoidal ROC area equivalence -/

section TrapezoidalRoc

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Trapezoidal area under the empirical ROC polyline
`(empiricalFpr neg (t k), empiricalTpr pos (t k))` evaluated along a threshold grid
`t : Fin (m + 1) → ℝ`. -/
noncomputable def trapezoidalRocArea (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, (1 / 2 : ℝ) * (empiricalTpr pos (t k.castSucc) + empiricalTpr pos (t k.succ)) *
    (empiricalFpr neg (t k.castSucc) - empiricalFpr neg (t k.succ))

/-- Unfolding formula for `trapezoidalRocArea`. -/
theorem trapezoidalRocArea_def (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) :
    trapezoidalRocArea pos neg t =
      ∑ k : Fin m, (1 / 2 : ℝ) * (empiricalTpr pos (t k.castSucc) + empiricalTpr pos (t k.succ)) *
        (empiricalFpr neg (t k.castSucc) - empiricalFpr neg (t k.succ)) :=
  rfl

/-- Indicator-sum expansion of `empiricalTpr`. -/
private lemma empiricalTpr_eq_sum_ite (pos : ι₁ → ℝ) (s : ℝ) :
    empiricalTpr pos s =
      (∑ i : ι₁, if s < pos i then (1 : ℝ) else 0) / (Fintype.card ι₁ : ℝ) := by
  rw [empiricalTpr_def, Finset.card_filter]; push_cast; rfl

/-- Any point `y` in `(t 0, t (Fin.last m)]` for a strictly increasing grid `t : Fin (m + 1) → ℝ`
lies in a unique half-open grid interval `(t k.castSucc, t k.succ]`. -/
private lemma existsUnique_grid_interval {m : ℕ} {t : Fin (m + 1) → ℝ} (hmono : StrictMono t)
    {y : ℝ} (hy₀ : t 0 < y) (hym : y ≤ t (Fin.last m)) :
    ∃! k : Fin m, t k.castSucc < y ∧ y ≤ t k.succ := by
  have hS : (Finset.univ.filter fun p : Fin (m + 1) ↦ y ≤ t p).Nonempty :=
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩⟩
  let p := (Finset.univ.filter fun q : Fin (m + 1) ↦ y ≤ t q).min' hS
  have hp_mem : y ≤ t p := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  have hp_ne : p ≠ 0 := fun h0 ↦ not_lt_of_ge (h0 ▸ hp_mem) hy₀
  obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hp_ne
  have hp_succ : y ≤ t k.succ := hk ▸ hp_mem
  have hk_lt : t k.castSucc < y := by
    by_contra hle
    push Not at hle
    have hmem_cs : k.castSucc ∈ Finset.univ.filter fun q : Fin (m + 1) ↦ y ≤ t q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hmin := (Finset.univ.filter fun q : Fin (m + 1) ↦ y ≤ t q).min'_le k.castSucc hmem_cs
    exact not_lt_of_ge (hk ▸ hmin) k.castSucc_lt_succ
  refine ⟨k, ⟨hk_lt, hp_succ⟩, fun k' ⟨hk'₁, hk'₂⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_succ : k'.succ ≤ k.castSucc := Nat.succ_le_of_lt hlt
    linarith [hmono.monotone hle_succ]
  · have hle_succ : k.succ ≤ k'.castSucc := Nat.succ_le_of_lt hgt
    linarith [hmono.monotone hle_succ]

/-- Pairwise grid-sum identity reducing a single `(pos i, neg j)` contribution across a separating
threshold grid `t` to `rocIndicator (pos i) (neg j)`. -/
private lemma sum_trapezoid_pair_eq_rocIndicator {m : ℕ} {t : Fin (m + 1) → ℝ}
    (hmono : StrictMono t) {x y : ℝ} (hy₀ : t 0 < y) (hym : y ≤ t (Fin.last m))
    (hsep : ∀ k : Fin m, t k.castSucc < x → x ≤ t k.succ →
      t k.castSucc < y → y ≤ t k.succ → x = y) :
    ∑ k : Fin m, (1 / 2 : ℝ) *
        ((if t k.castSucc < x then (1 : ℝ) else 0) + (if t k.succ < x then (1 : ℝ) else 0)) *
        ((if t k.castSucc < y then (1 : ℝ) else 0) - (if t k.succ < y then (1 : ℝ) else 0)) =
      rocIndicator x y := by
  obtain ⟨k₀, ⟨hk₀_lt, hk₀_le⟩, hk₀_uniq⟩ := existsUnique_grid_interval hmono hy₀ hym
  rw [Finset.sum_eq_single k₀]
  · have hnot_succ_y : ¬ t k₀.succ < y := not_lt_of_ge hk₀_le
    simp only [hk₀_lt, hnot_succ_y, ↓reduceIte, sub_zero, mul_one]
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hx₁ : t k₀.castSucc < x := lt_trans hk₀_lt hlt
      have hx₂ : t k₀.succ < x := by
        by_contra hle; push Not at hle
        exact hlt.ne' (hsep k₀ hx₁ hle hk₀_lt hk₀_le)
      simp only [hx₁, hx₂, ↓reduceIte, rocIndicator_of_lt hlt]; norm_num
    · simp only [hk₀_lt, hnot_succ_y, ↓reduceIte, add_zero, mul_one, rocIndicator_self]
    · have hx₂ : ¬ t k₀.succ < x := not_lt_of_ge (le_trans hgt.le hk₀_le)
      have hx₁ : ¬ t k₀.castSucc < x := fun hlt' ↦
        hgt.ne (hsep k₀ hlt' (le_trans hgt.le hk₀_le) hk₀_lt hk₀_le)
      simp only [hx₁, hx₂, ↓reduceIte, add_zero, mul_zero, rocIndicator_of_gt hgt]
  · intro k _ hk_ne
    by_cases h1 : t k.castSucc < y
    · have h2 : t k.succ < y := by
        by_contra hle; push Not at hle; exact hk_ne (hk₀_uniq k ⟨h1, hle⟩)
      simp [h1, h2]
    · have h2 : ¬ t k.succ < y := fun hlt' ↦ h1 (lt_trans (hmono k.castSucc_lt_succ) hlt')
      simp [h1, h2]
  · exact fun hmem ↦ absurd (Finset.mem_univ k₀) hmem

/-- **Fawcett–Mann–Whitney Trapezoidal ROC Area Theorem**: for any strictly increasing threshold
grid `t : Fin (m + 1) → ℝ` covering all negative scores (`t 0 < neg j ≤ t (Fin.last m)`) and
separating every distinct positive-negative score pair across half-open grid bins
`(t k.castSucc, t k.succ]`, the trapezoidal ROC area equals the empirical Mann–Whitney–Wilcoxon
AUC. -/
theorem trapezoidalRocArea_eq_empiricalAuc (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (hmono : StrictMono t)
    (hneg : ∀ j, t 0 < neg j ∧ neg j ≤ t (Fin.last m))
    (hsep : ∀ k : Fin m, ∀ i j, t k.castSucc < pos i → pos i ≤ t k.succ →
      t k.castSucc < neg j → neg j ≤ t k.succ → pos i = neg j) :
    trapezoidalRocArea pos neg t = empiricalAuc pos neg := by
  rw [trapezoidalRocArea_def, empiricalAuc_def]
  have hterm : ∀ k : Fin m,
      (1 / 2 : ℝ) * (empiricalTpr pos (t k.castSucc) + empiricalTpr pos (t k.succ)) *
        (empiricalFpr neg (t k.castSucc) - empiricalFpr neg (t k.succ)) =
      (∑ i : ι₁, ∑ j : ι₂, (1 / 2 : ℝ) *
        ((if t k.castSucc < pos i then (1 : ℝ) else 0) +
          (if t k.succ < pos i then (1 : ℝ) else 0)) *
        ((if t k.castSucc < neg j then (1 : ℝ) else 0) -
          (if t k.succ < neg j then (1 : ℝ) else 0))) /
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
    intro k
    rw [empiricalFpr_eq_empiricalTpr, empiricalFpr_eq_empiricalTpr,
      empiricalTpr_eq_sum_ite, empiricalTpr_eq_sum_ite,
      empiricalTpr_eq_sum_ite, empiricalTpr_eq_sum_ite,
      ← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      mul_assoc, div_mul_div_comm, ← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_trapezoid_pair_eq_rocIndicator hmono (hneg j).1
    (hneg j).2 (fun k hx₁ hx₂ hy₁ hy₂ ↦ hsep k i j hx₁ hx₂ hy₁ hy₂)

/-- For any finite positive and negative score families `pos` and `neg`, there exists a strictly
increasing threshold grid `t : Fin (m + 1) → ℝ` covering all positive and negative scores and
separating all distinct pairs, on which `trapezoidalRocArea pos neg t = empiricalAuc pos neg`. -/
theorem exists_trapezoidalRocArea_eq_empiricalAuc (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
      StrictMono t ∧
      (∀ i, t 0 < pos i ∧ pos i ≤ t (Fin.last m)) ∧
      (∀ j, t 0 < neg j ∧ neg j ≤ t (Fin.last m)) ∧
      (∀ k : Fin m, ∀ i j, t k.castSucc < pos i → pos i ≤ t k.succ →
        t k.castSucc < neg j → neg j ≤ t k.succ → pos i = neg j) ∧
      trapezoidalRocArea pos neg t = empiricalAuc pos neg := by
  let S : Finset ℝ := Finset.univ.image pos ∪ Finset.univ.image neg
  let a : ℝ := if h : S.Nonempty then S.min' h - 1 else 0
  have ha_lt : ∀ x ∈ S, a < x := fun x hx ↦ by
    have hne : S.Nonempty := ⟨x, hx⟩
    simp only [a, hne, ↓reduceDIte]; linarith [S.min'_le x hx]
  let S' : Finset ℝ := insert a S
  have hcard : S'.card = S.card + 1 :=
    Finset.card_insert_of_notMem (fun ha ↦ lt_irrefl a (ha_lt a ha))
  let e : Fin (S.card + 1) ↪o ℝ := S'.orderEmbOfFin hcard
  have hrange : ∀ x ∈ S', ∃ p : Fin (S.card + 1), e p = x := fun x hx ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S' hcard] at hx; exact hx
  have hcover : ∀ x ∈ S, e 0 < x ∧ x ≤ e (Fin.last S.card) := fun x hx ↦ by
    obtain ⟨pa, hpa⟩ := hrange a (Finset.mem_insert_self a S)
    obtain ⟨px, hpx⟩ := hrange x (Finset.mem_insert_of_mem hx)
    exact ⟨lt_of_le_of_lt (hpa ▸ e.monotone (Fin.zero_le pa)) (ha_lt x hx),
      hpx ▸ e.monotone (Fin.le_last px)⟩
  have hpos_cov : ∀ i, e 0 < pos i ∧ pos i ≤ e (Fin.last S.card) := fun i ↦
    hcover (pos i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hneg_cov : ∀ j, e 0 < neg j ∧ neg j ≤ e (Fin.last S.card) := fun j ↦
    hcover (neg j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hbin : ∀ (k : Fin S.card) {x : ℝ}, x ∈ S →
      e k.castSucc < x → x ≤ e k.succ → x = e k.succ := by
    intro k x hx hlt hle
    obtain ⟨p, rfl⟩ := hrange x (Finset.mem_insert_of_mem hx)
    have hp1 : k.val < p.val := by
      simpa only [Fin.lt_def, Fin.val_castSucc] using e.strictMono.lt_iff_lt.mp hlt
    have hp2 : p.val ≤ k.val + 1 := by
      simpa only [Fin.le_def, Fin.val_succ] using e.strictMono.le_iff_le.mp hle
    congr 1; ext; simp only [Fin.val_succ]; omega
  have hsep : ∀ k : Fin S.card, ∀ i j, e k.castSucc < pos i → pos i ≤ e k.succ →
      e k.castSucc < neg j → neg j ≤ e k.succ → pos i = neg j := fun k i j hx₁ hx₂ hy₁ hy₂ ↦ by
    rw [hbin k (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hx₁ hx₂,
      hbin k (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hy₁ hy₂]
  exact ⟨S.card, e, e.strictMono, hpos_cov, hneg_cov, hsep,
    trapezoidalRocArea_eq_empiricalAuc pos neg e e.strictMono hneg_cov hsep⟩

end TrapezoidalRoc

/-! ### Measure-theoretic / distributional ROC-AUC -/

section DistributionalAuc

/-- Distributional ROC-AUC of positive-class score law `P₁` versus negative-class score law `P₀`:
the expectation of `rocIndicator p.1 p.2` under the product measure `P₁.prod P₀`, corresponding to
`ℙ(X₁ > X₀) + (1 / 2) * ℙ(X₁ = X₀)` for independent `X₁ ~ P₁` and `X₀ ~ P₀`. -/
noncomputable def distributionalAuc (P₁ P₀ : Measure ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, rocIndicator p.1 p.2 ∂(P₁.prod P₀)

/-- Unfolding formula for `distributionalAuc`. -/
theorem distributionalAuc_def (P₁ P₀ : Measure ℝ) :
    distributionalAuc P₁ P₀ = ∫ p : ℝ × ℝ, rocIndicator p.1 p.2 ∂(P₁.prod P₀) :=
  rfl

/-- `distributionalAuc` is nonnegative for any Borel measures `P₁` and `P₀`. -/
theorem distributionalAuc_nonneg (P₁ P₀ : Measure ℝ) : 0 ≤ distributionalAuc P₁ P₀ := by
  rw [distributionalAuc_def]
  exact integral_nonneg fun p ↦ rocIndicator_nonneg p.1 p.2

/-- For probability measures `P₁` and `P₀`, `distributionalAuc P₁ P₀ ≤ 1`. -/
theorem distributionalAuc_le_one (P₁ P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    distributionalAuc P₁ P₀ ≤ 1 := by
  rw [distributionalAuc_def]
  calc
    ∫ p : ℝ × ℝ, rocIndicator p.1 p.2 ∂(P₁.prod P₀)
        ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(P₁.prod P₀) :=
      integral_mono (integrable_rocIndicator P₁ P₀) (integrable_const 1)
        (fun p ↦ rocIndicator_le_one p.1 p.2)
    _ = 1 := by simp

/-- For probability measures `P₁` and `P₀`, `distributionalAuc P₁ P₀ ∈ [0, 1]`. -/
theorem distributionalAuc_mem_Icc (P₁ P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    distributionalAuc P₁ P₀ ∈ Set.Icc 0 1 :=
  ⟨distributionalAuc_nonneg P₁ P₀, distributionalAuc_le_one P₁ P₀⟩

/-- Swapping two probability score distributions reflects `distributionalAuc` across `1 / 2`:
`distributionalAuc P₁ P₀ + distributionalAuc P₀ P₁ = 1`. -/
theorem distributionalAuc_add_swap (P₁ P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] :
    distributionalAuc P₁ P₀ + distributionalAuc P₀ P₁ = 1 := by
  rw [distributionalAuc_def, distributionalAuc_def]
  have hswap : ∫ p : ℝ × ℝ, rocIndicator p.1 p.2 ∂(P₀.prod P₁) =
      ∫ p : ℝ × ℝ, rocIndicator p.2 p.1 ∂(P₁.prod P₀) :=
    integral_prod_swap (fun p : ℝ × ℝ ↦ rocIndicator p.2 p.1)
  have hint_swap : Integrable (fun p : ℝ × ℝ ↦ rocIndicator p.2 p.1) (P₁.prod P₀) := by
    refine Integrable.of_bound
      (measurable_rocIndicator.comp measurable_swap).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (rocIndicator_nonneg p.2 p.1)]
    exact rocIndicator_le_one p.2 p.1
  rw [hswap, ← integral_add (integrable_rocIndicator P₁ P₀) hint_swap]
  simp_rw [rocIndicator_add_swap]
  simp

/-- Any probability score distribution compared against itself has chance-level AUC `1 / 2`. -/
theorem distributionalAuc_self (P : Measure ℝ) [IsProbabilityMeasure P] :
    distributionalAuc P P = 1 / 2 := by
  linarith [distributionalAuc_add_swap P P]

/-- Decomposition of `distributionalAuc` into the strict-inequality probability plus half the tie
probability under `P₁.prod P₀`. -/
theorem distributionalAuc_eq_measureReal_lt_add_half_eq (P₁ P₀ : Measure ℝ)
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₀] :
    distributionalAuc P₁ P₀ =
      (P₁.prod P₀).real {p : ℝ × ℝ | p.2 < p.1} +
        (1 / 2 : ℝ) * (P₁.prod P₀).real {p : ℝ × ℝ | p.2 = p.1} := by
  have hlt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have heq : MeasurableSet {p : ℝ × ℝ | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  have hdecomp : ∀ p : ℝ × ℝ, rocIndicator p.1 p.2 =
      Set.indicator {q : ℝ × ℝ | q.2 < q.1} (fun _ ↦ (1 : ℝ)) p +
        Set.indicator {q : ℝ × ℝ | q.2 = q.1} (fun _ ↦ (1 / 2 : ℝ)) p := fun p ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rcases lt_trichotomy p.2 p.1 with h | h | h
    · simp [h, ne_of_lt h]
    · simp [h, rocIndicator_self]
    · simp [h, not_lt.mpr h.le, ne_of_gt h]
  rw [distributionalAuc_def]
  simp_rw [hdecomp]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hlt)
    ((integrable_const (1 / 2 : ℝ)).indicator heq),
    integral_indicator_const _ hlt, integral_indicator_const _ heq,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (1 / 2 : ℝ)]

/-- Pushing score measures forward along a strictly increasing function `f : ℝ → ℝ` (with finite
negative score measure `P₀`) leaves `distributionalAuc` invariant. -/
theorem distributionalAuc_map_strictMono (P₁ P₀ : Measure ℝ)
    [IsFiniteMeasure P₀] {f : ℝ → ℝ} (hf : StrictMono f) :
    distributionalAuc (P₁.map f) (P₀.map f) = distributionalAuc P₁ P₀ := by
  have hfm : Measurable f := hf.monotone.measurable
  rw [distributionalAuc_def, distributionalAuc_def, Measure.map_prod_map P₁ P₀ hfm hfm,
    integral_map (hfm.prodMap hfm).aemeasurable measurable_rocIndicator.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    rocIndicator_comp_strictMono hf p.1 p.2)

/-- **Empirical-to-Distributional AUC Bridge**: evaluating `distributionalAuc` on the empirical
probability measures `TauCeti.Probability.empiricalMeasureOfFintype` of nonempty finite score
families `pos` and `neg` recovers `empiricalAuc pos neg`. -/
theorem distributionalAuc_empiricalMeasureOfFintype {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (pos : ι₁ → ℝ) (neg : ι₂ → ℝ) :
    distributionalAuc
      (TauCeti.Probability.empiricalMeasureOfFintype pos : Measure ℝ)
      (TauCeti.Probability.empiricalMeasureOfFintype neg : Measure ℝ) =
      empiricalAuc pos neg := by
  rw [distributionalAuc_def, integral_prod _ (integrable_rocIndicator _ _)]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, rocIndicator x y ∂(TauCeti.Probability.empiricalMeasureOfFintype neg : Measure ℝ) =
        ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ j : ι₂, rocIndicator x (neg j) := fun x ↦ by
    have hsm : StronglyMeasurable (fun y : ℝ ↦ rocIndicator x y) :=
      (measurable_rocIndicator.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, smul_eq_mul]
  simp_rw [hinner]
  have houter_sm : StronglyMeasurable
      (fun x : ℝ ↦ ((Fintype.card ι₂ : ℕ) : ℝ)⁻¹ * ∑ j : ι₂, rocIndicator x (neg j)) :=
    StronglyMeasurable.const_mul
      ((Finset.measurable_sum (Finset.univ : Finset ι₂) fun j _ ↦
        measurable_rocIndicator.comp
          (measurable_id.prodMk (measurable_const (a := neg j)))).stronglyMeasurable) _
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype houter_sm, smul_eq_mul,
    ← Finset.mul_sum, empiricalAuc_def]
  ring

end DistributionalAuc

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Completely separated scores on `Fin 2` (`![2, 3]` vs `![0, 1]`) achieve `empiricalAuc = 1`. -/
theorem empiricalAuc_fin2_separated :
    empiricalAuc (![2, 3] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 1 := by
  rw [empiricalAuc_eq_one_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Identical scores on `Fin 2` (`![0, 1]` vs `![0, 1]`) achieve chance-level
`empiricalAuc = 1 / 2`. -/
theorem empiricalAuc_fin2_identical :
    empiricalAuc (![0, 1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 1 / 2 :=
  empiricalAuc_self (![0, 1] : Fin 2 → ℝ)

/-- Completely reversed scores on `Fin 2` (`![0, 1]` vs `![2, 3]`) achieve `empiricalAuc = 0`. -/
theorem empiricalAuc_fin2_reversed :
    empiricalAuc (![0, 1] : Fin 2 → ℝ) (![2, 3] : Fin 2 → ℝ) = 0 := by
  rw [empiricalAuc_eq_zero_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Partially overlapping scores on `Fin 2` (`![1, 3]` vs `![0, 2]`) achieve
`empiricalAuc = 3 / 4`. -/
theorem empiricalAuc_fin2_overlapping :
    empiricalAuc (![1, 3] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℝ) = 3 / 4 := by
  rw [empiricalAuc_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  rw [rocIndicator_of_lt (by norm_num : (0 : ℝ) < 1),
    rocIndicator_of_gt (by norm_num : (1 : ℝ) < 2),
    rocIndicator_of_lt (by norm_num : (0 : ℝ) < 3),
    rocIndicator_of_lt (by norm_num : (2 : ℝ) < 3)]
  norm_num

/-- Tied scores on `Fin 2` (`![1, 2]` vs `![0, 1]`) achieve `empiricalAuc = 7 / 8`, witnessing
the half-credit tie contribution. -/
theorem empiricalAuc_fin2_tied :
    empiricalAuc (![1, 2] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 7 / 8 := by
  rw [empiricalAuc_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  rw [rocIndicator_of_lt (by norm_num : (0 : ℝ) < 1), rocIndicator_self 1,
    rocIndicator_of_lt (by norm_num : (0 : ℝ) < 2),
    rocIndicator_of_lt (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Explicit trapezoidal ROC area on the separating threshold grid `![-1, 0, 1, 2, 3]` for
partially overlapping `Fin 2` scores equals `3 / 4`. -/
theorem trapezoidalRocArea_fin2_overlapping :
    trapezoidalRocArea (![1, 3] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℝ)
      (![-1, 0, 1, 2, 3] : Fin 5 → ℝ) = 3 / 4 := by
  rw [trapezoidalRocArea_eq_empiricalAuc _ _ _ ?_ ?_ ?_, empiricalAuc_fin2_overlapping]
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro k i j hx₁ hx₂ hy₁ hy₂
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Distributional AUC of separated point masses `Measure.dirac 1` vs `Measure.dirac 0` equals
`1`. -/
theorem distributionalAuc_dirac_separated :
    distributionalAuc (Measure.dirac (1 : ℝ)) (Measure.dirac (0 : ℝ)) = 1 := by
  rw [distributionalAuc_def, Measure.dirac_prod_dirac,
    integral_dirac' _ _ measurable_rocIndicator.stronglyMeasurable]
  exact rocIndicator_of_lt (by norm_num)

/-- Distributional AUC of a point mass against itself equals `1 / 2`. -/
theorem distributionalAuc_dirac_self (x : ℝ) :
    distributionalAuc (Measure.dirac x) (Measure.dirac x) = 1 / 2 :=
  distributionalAuc_self (Measure.dirac x)

end Witnesses

end ProbabilityTheory
