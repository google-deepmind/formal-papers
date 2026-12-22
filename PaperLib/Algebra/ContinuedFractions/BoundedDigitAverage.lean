module

public import PaperLib.Algebra.ContinuedFractions.DigitAverage.BlockInsertion
public import PaperLib.Algebra.ContinuedFractions.DigitAverage.CantorDimension
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Continued Fractions with Bounded Digit Averages

This module studies the subsets of `(0, 1)` consisting of irrational real numbers whose simple
continued-fraction partial quotients `a₁, a₂, …` have bounded arithmetic prefix averages or
bounded asymptotic upper average (`limsup`) at threshold `α ∈ ℝ`, together with their Hausdorff
dimension properties and Cesaratto–Vallée's continuity and full-dimension limit theorem.

1. **Bounded-average continued-fraction sets (`GenContFract.boundedPrefixAvgSet`,
   `GenContFract.boundedPrefixAvgSetLe`, `GenContFract.boundedLimsupAvgSet`)**: sets of points
   `x = [0; a₁, a₂, …] = infEvalInt 0 a` with `aᵢ ≥ 1` satisfying strict prefix-average bounds
   `∑_{i=1}^n aᵢ < n α`, non-strict prefix-average bounds `∑_{i=1}^n aᵢ ≤ n α`, or asymptotic
   upper-average bounds `limsup_{n → ∞} ((∑_{i=1}^n aᵢ) / n) < α` in `ℝ≥0∞`.
2. **Inclusions, canonical-digit characterizations, and sharp threshold behavior**: enclosure in
   `Set.Ioo 0 1`, characterizations via `Irrational x` and `GenContFract.cfDigit`, monotonicity
   in `α`, upper bound `dimH ≤ 1`, emptiness for `α ≤ 1` (strict and `limsup`) and `α < 1`
   (non-strict), singleton evaluation `boundedPrefixAvgSetLe 1 = {[0; 1, 1, …]}` of Hausdorff
   dimension `0`, nonemptiness on `(1, ∞)`, and set-level incomparability at `α = 2`.
3. **Bi-Lipschitz Gauss-branch invariance**: prepending `1`'s via `gaussBranch 1` (`x ↦ (1 + x)⁻¹`)
   is `4`-anti-Lipschitz on `[0, 1]`, yielding `dimH (boundedPrefixAvgSet α) =
   dimH (boundedPrefixAvgSetLe α)` for `1 < α` (and all `α ∈ ℝ`) plus the unconditional bound
   `dimH (boundedLimsupAvgSet α) ≤ dimH (boundedPrefixAvgSet α)` under standard Lean axioms.
4. **Cesaratto–Vallée theorem and asymptotic-average corollaries**: continuity of
   `α ↦ dimH (boundedPrefixAvgSet α)` on `(1, ∞)` and convergence to `1` as `α → ∞`
   (`GenContFract.cesaratto_vallee_dimH_boundedPrefixAvgSet`), yielding
   `dimH (boundedLimsupAvgSet α) = dimH (boundedPrefixAvgSet α)` for all `α ∈ ℝ`.

## Main declarations

- `GenContFract.boundedPrefixAvgSet`, `GenContFract.boundedPrefixAvgSetLe`,
  `GenContFract.boundedLimsupAvgSet`, `GenContFract.boundedPrefixAvgSet_def`,
  `GenContFract.boundedPrefixAvgSetLe_def`, `GenContFract.boundedLimsupAvgSet_def`,
  `GenContFract.mem_boundedPrefixAvgSet_iff`, `GenContFract.mem_boundedPrefixAvgSetLe_iff`,
  `GenContFract.mem_boundedLimsupAvgSet_iff`.
- `GenContFract.boundedPrefixAvgSet_subset_le`, `GenContFract.boundedPrefixAvgSetLe_subset_Ioo`,
  `GenContFract.boundedPrefixAvgSet_subset_Ioo`, `GenContFract.boundedLimsupAvgSet_subset_Ioo`,
  `GenContFract.mem_boundedPrefixAvgSet_iff_cfDigit`,
  `GenContFract.mem_boundedPrefixAvgSetLe_iff_cfDigit`,
  `GenContFract.mem_boundedLimsupAvgSet_iff_cfDigit`.
- `GenContFract.boundedPrefixAvgSet_mono`, `GenContFract.boundedPrefixAvgSetLe_mono`,
  `GenContFract.boundedLimsupAvgSet_mono`, `GenContFract.boundedPrefixAvgSetLe_subset_limsup_of_lt`,
  `GenContFract.boundedPrefixAvgSet_subset_limsup_of_lt`,
  `GenContFract.dimH_boundedPrefixAvgSet_mono`, `GenContFract.dimH_boundedPrefixAvgSetLe_mono`,
  `GenContFract.dimH_boundedLimsupAvgSet_mono`, `GenContFract.dimH_boundedPrefixAvgSet_le_one`,
  `GenContFract.dimH_boundedPrefixAvgSetLe_le_one`, `GenContFract.dimH_boundedLimsupAvgSet_le_one`.
- `GenContFract.boundedPrefixAvgSet_eq_empty_of_le_one`,
  `GenContFract.dimH_boundedPrefixAvgSet_of_le_one`,
  `GenContFract.boundedPrefixAvgSetLe_eq_empty_of_lt_one`,
  `GenContFract.dimH_boundedPrefixAvgSetLe_of_lt_one`,
  `GenContFract.boundedLimsupAvgSet_eq_empty_of_le_one`,
  `GenContFract.dimH_boundedLimsupAvgSet_of_le_one`,
  `GenContFract.boundedPrefixAvgSetLe_one`, `GenContFract.dimH_boundedPrefixAvgSetLe_one`,
  `GenContFract.boundedPrefixAvgSet_one_ne_le`,
  `GenContFract.boundedPrefixAvgSet_nonempty_of_one_lt`,
  `GenContFract.boundedPrefixAvgSetLe_nonempty_of_one_le`,
  `GenContFract.boundedLimsupAvgSet_nonempty_of_one_lt`,
  `GenContFract.not_boundedPrefixAvgSet_subset_limsup_two`,
  `GenContFract.not_boundedLimsupAvgSet_subset_le_two`.
- `GenContFract.gaussBranch_one_image_boundedPrefixAvgSetLe_subset`,
  `GenContFract.dimH_boundedPrefixAvgSet_eq_le`,
  `GenContFract.dimH_boundedPrefixAvgSet_eq_dimH_le`,
  `GenContFract.dimH_boundedLimsupAvgSet_le`.
- `GenContFract.cesaratto_vallee_dimH_boundedPrefixAvgSet`,
  `GenContFract.continuousOn_dimH_boundedPrefixAvgSet`,
  `GenContFract.tendsto_dimH_boundedPrefixAvgSet_atTop`,
  `GenContFract.continuousOn_dimH_boundedPrefixAvgSetLe`,
  `GenContFract.tendsto_dimH_boundedPrefixAvgSetLe_atTop`,
  `GenContFract.dimH_boundedLimsupAvgSet_eq`, `GenContFract.dimH_boundedLimsupAvgSet_eq_le`,
  `GenContFract.continuousOn_dimH_boundedLimsupAvgSet`,
  `GenContFract.tendsto_dimH_boundedLimsupAvgSet_atTop`.

## References

* Kanji Inui, *Understanding the limit sets generated by general iterated function systems on
  unbounded spaces*, arXiv:2303.17153 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal

namespace GenContFract

/-! ### Bounded-Average Continued-Fraction Sets -/

section Definitions

/-- Irrational numbers `x = [0; a₁, a₂, …] ∈ (0, 1)` whose partial quotients satisfy the strict
prefix-average bound `∑_{i=1}^n aᵢ < n * α` for every `n ≥ 1`. -/
def boundedPrefixAvgSet (α : ℝ) : Set ℝ :=
  { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
    (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) < (n : ℝ) * α) ∧ x = infEvalInt 0 a }

theorem boundedPrefixAvgSet_def (α : ℝ) :
    boundedPrefixAvgSet α = { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) < (n : ℝ) * α) ∧ x = infEvalInt 0 a } := by
  rfl

@[simp, grind =]
theorem mem_boundedPrefixAvgSet_iff {α x : ℝ} :
    x ∈ boundedPrefixAvgSet α ↔ ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) < (n : ℝ) * α) ∧ x = infEvalInt 0 a := by
  rfl

/-- Irrational numbers `x = [0; a₁, a₂, …] ∈ (0, 1)` whose partial quotients satisfy the
non-strict prefix-average bound `∑_{i=1}^n aᵢ ≤ n * α` for every `n ≥ 1`. -/
def boundedPrefixAvgSetLe (α : ℝ) : Set ℝ :=
  { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
    (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) ≤ (n : ℝ) * α) ∧ x = infEvalInt 0 a }

theorem boundedPrefixAvgSetLe_def (α : ℝ) :
    boundedPrefixAvgSetLe α = { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) ≤ (n : ℝ) * α) ∧ x = infEvalInt 0 a } := by
  rfl

@[simp, grind =]
theorem mem_boundedPrefixAvgSetLe_iff {α x : ℝ} :
    x ∈ boundedPrefixAvgSetLe α ↔ ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      (∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) ≤ (n : ℝ) * α) ∧ x = infEvalInt 0 a := by
  rfl

/-- Irrational numbers `x = [0; a₁, a₂, …] ∈ (0, 1)` whose partial quotients satisfy the strict
asymptotic upper-average bound `limsup_{n → ∞} ((∑_{i=1}^{n+1} aᵢ) / (n + 1)) < α` in `ℝ≥0∞`. -/
def boundedLimsupAvgSet (α : ℝ) : Set ℝ :=
  { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
    Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop < ENNReal.ofReal α ∧ x = infEvalInt 0 a }

theorem boundedLimsupAvgSet_def (α : ℝ) :
    boundedLimsupAvgSet α = { x : ℝ | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop < ENNReal.ofReal α ∧ x = infEvalInt 0 a } := by
  rfl

@[simp, grind =]
theorem mem_boundedLimsupAvgSet_iff {α x : ℝ} :
    x ∈ boundedLimsupAvgSet α ↔ ∃ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) ∧
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop < ENNReal.ofReal α ∧ x = infEvalInt 0 a := by
  rfl

end Definitions

/-! ### Inclusions, Monotonicity, Dimension Bounds, and Sharp Base Cases -/

section BasicProperties

private lemma infEvalInt_congr_pos (a₀ : ℤ) {a b : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = b i) :
    infEvalInt a₀ a = infEvalInt a₀ b := by
  have hfn : (fun i : ℕ ↦ a (i + 1)) = fun i : ℕ ↦ b (i + 1) :=
    funext fun i ↦ h (i + 1) (by omega)
  have hfin : finEvalInt a₀ a = finEvalInt a₀ b := by ext n; simp only [finEvalInt_def, hfn]
  rw [infEvalInt_def, infEvalInt_def, hfin]

private lemma one_le_sum_Icc {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (n : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n, (a i : ℝ) :=
  (show (n : ℝ) = ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) by simp).trans_le <|
    Finset.sum_le_sum fun i hi ↦ mod_cast ha i (Finset.mem_Icc.mp hi).1

private lemma sum_Icc_cfDigit_infEvalInt_zero {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (cfDigit (infEvalInt 0 a) i : ℝ) = ∑ i ∈ Finset.Icc 1 n, (a i : ℝ) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [cfDigit_infEvalInt_zero ha (Finset.mem_Icc.mp hi).1]

/-- Strict prefix-average bounds imply non-strict prefix-average bounds. -/
theorem boundedPrefixAvgSet_subset_le (α : ℝ) :
    boundedPrefixAvgSet α ⊆ boundedPrefixAvgSetLe α := by
  rintro x ⟨a, ha, hsum, rfl⟩; exact ⟨a, ha, fun n hn ↦ (hsum n hn).le, rfl⟩

/-- Every element of `boundedPrefixAvgSetLe α` lies strictly between `0` and `1`. -/
theorem boundedPrefixAvgSetLe_subset_Ioo (α : ℝ) : boundedPrefixAvgSetLe α ⊆ Set.Ioo 0 1 := by
  rintro x ⟨a, ha, -, rfl⟩; exact ⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩

/-- Every element of `boundedPrefixAvgSet α` lies strictly between `0` and `1`. -/
theorem boundedPrefixAvgSet_subset_Ioo (α : ℝ) : boundedPrefixAvgSet α ⊆ Set.Ioo 0 1 :=
  (boundedPrefixAvgSet_subset_le α).trans (boundedPrefixAvgSetLe_subset_Ioo α)

/-- Every element of `boundedLimsupAvgSet α` lies strictly between `0` and `1`. -/
theorem boundedLimsupAvgSet_subset_Ioo (α : ℝ) : boundedLimsupAvgSet α ⊆ Set.Ioo 0 1 := by
  rintro x ⟨a, ha, -, rfl⟩; exact ⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩

/-- Characterization of `boundedPrefixAvgSet α` via `Irrational` and `cfDigit`. -/
theorem mem_boundedPrefixAvgSet_iff_cfDigit {α x : ℝ} :
    x ∈ boundedPrefixAvgSet α ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      ∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (cfDigit x i : ℝ)) < (n : ℝ) * α := by
  refine ⟨fun ⟨a, ha, hsum, hx⟩ ↦ hx ▸ ⟨⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩,
    irrational_infEvalInt 0 ha, fun n hn ↦ (sum_Icc_cfDigit_infEvalInt_zero ha n).symm ▸ hsum n hn⟩,
    fun ⟨hx, hirr, hsum⟩ ↦ ?_⟩
  have hIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hd := (irrational_iff_forall_one_le_cfDigit hIco).mp hirr
  exact ⟨cfDigit x, hd, hsum, eq_infEvalInt_of_one_le_cfDigit hIco hd⟩

/-- Characterization of `boundedPrefixAvgSetLe α` via `Irrational` and `cfDigit`. -/
theorem mem_boundedPrefixAvgSetLe_iff_cfDigit {α x : ℝ} :
    x ∈ boundedPrefixAvgSetLe α ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      ∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 n, (cfDigit x i : ℝ)) ≤ (n : ℝ) * α := by
  refine ⟨fun ⟨a, ha, hsum, hx⟩ ↦ hx ▸ ⟨⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩,
    irrational_infEvalInt 0 ha, fun n hn ↦ (sum_Icc_cfDigit_infEvalInt_zero ha n).symm ▸ hsum n hn⟩,
    fun ⟨hx, hirr, hsum⟩ ↦ ?_⟩
  have hIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hd := (irrational_iff_forall_one_le_cfDigit hIco).mp hirr
  exact ⟨cfDigit x, hd, hsum, eq_infEvalInt_of_one_le_cfDigit hIco hd⟩

/-- Characterization of `boundedLimsupAvgSet α` via `Irrational` and `cfDigit`. -/
theorem mem_boundedLimsupAvgSet_iff_cfDigit {α x : ℝ} :
    x ∈ boundedLimsupAvgSet α ↔ x ∈ Set.Ioo 0 1 ∧ Irrational x ∧
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (cfDigit x i : ℝ)) /
          ((n + 1 : ℕ) : ℝ))) Filter.atTop < ENNReal.ofReal α := by
  refine ⟨?_, fun ⟨hx, hirr, hlim⟩ ↦ ?_⟩
  · rintro ⟨a, ha, hlim, rfl⟩
    refine ⟨⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩, irrational_infEvalInt 0 ha, ?_⟩
    simpa only [sum_Icc_cfDigit_infEvalInt_zero ha] using hlim
  · have hIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hd := (irrational_iff_forall_one_le_cfDigit hIco).mp hirr
    exact ⟨cfDigit x, hd, hlim, eq_infEvalInt_of_one_le_cfDigit hIco hd⟩

/-- Monotonicity of `boundedPrefixAvgSet` with respect to the threshold `α`. -/
theorem boundedPrefixAvgSet_mono {α β : ℝ} (h : α ≤ β) :
    boundedPrefixAvgSet α ⊆ boundedPrefixAvgSet β := by
  rintro x ⟨a, ha, hsum, rfl⟩
  exact ⟨a, ha, fun n hn ↦ (hsum n hn).trans_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)),
    rfl⟩

/-- Monotonicity of `boundedPrefixAvgSetLe` with respect to the threshold `α`. -/
theorem boundedPrefixAvgSetLe_mono {α β : ℝ} (h : α ≤ β) :
    boundedPrefixAvgSetLe α ⊆ boundedPrefixAvgSetLe β := by
  rintro x ⟨a, ha, hsum, rfl⟩
  exact ⟨a, ha, fun n hn ↦ (hsum n hn).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)), rfl⟩

/-- Monotonicity of `boundedLimsupAvgSet` with respect to the threshold `α`. -/
theorem boundedLimsupAvgSet_mono {α β : ℝ} (h : α ≤ β) :
    boundedLimsupAvgSet α ⊆ boundedLimsupAvgSet β := by
  rintro x ⟨a, ha, hlim, rfl⟩; exact ⟨a, ha, hlim.trans_le (ENNReal.ofReal_le_ofReal h), rfl⟩

/-- If `α < β`, every sequence with prefix averages `≤ α` has asymptotic upper average `< β`. -/
theorem boundedPrefixAvgSetLe_subset_limsup_of_lt {α β : ℝ} (h : α < β) :
    boundedPrefixAvgSetLe α ⊆ boundedLimsupAvgSet β := by
  rintro x ⟨a, ha, hsum, rfl⟩
  have hα1 : 1 ≤ α := by
    have h1 := hsum 1 le_rfl; have ha1 : (1 : ℝ) ≤ a 1 := mod_cast ha 1 le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at h1; linarith
  have hle : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop ≤ ENNReal.ofReal α := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun n ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), mul_comm]
    exact hsum (n + 1) (by omega)
  exact ⟨a, ha, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < β)).mpr h), rfl⟩

/-- If `α < β`, `boundedPrefixAvgSet α ⊆ boundedLimsupAvgSet β`. -/
theorem boundedPrefixAvgSet_subset_limsup_of_lt {α β : ℝ} (h : α < β) :
    boundedPrefixAvgSet α ⊆ boundedLimsupAvgSet β :=
  (boundedPrefixAvgSet_subset_le α).trans (boundedPrefixAvgSetLe_subset_limsup_of_lt h)

/-- Monotonicity of Hausdorff dimension on `boundedPrefixAvgSet`. -/
theorem dimH_boundedPrefixAvgSet_mono {α β : ℝ} (h : α ≤ β) :
    dimH (boundedPrefixAvgSet α) ≤ dimH (boundedPrefixAvgSet β) :=
  dimH_mono (boundedPrefixAvgSet_mono h)

/-- Monotonicity of Hausdorff dimension on `boundedPrefixAvgSetLe`. -/
theorem dimH_boundedPrefixAvgSetLe_mono {α β : ℝ} (h : α ≤ β) :
    dimH (boundedPrefixAvgSetLe α) ≤ dimH (boundedPrefixAvgSetLe β) :=
  dimH_mono (boundedPrefixAvgSetLe_mono h)

/-- Monotonicity of Hausdorff dimension on `boundedLimsupAvgSet`. -/
theorem dimH_boundedLimsupAvgSet_mono {α β : ℝ} (h : α ≤ β) :
    dimH (boundedLimsupAvgSet α) ≤ dimH (boundedLimsupAvgSet β) :=
  dimH_mono (boundedLimsupAvgSet_mono h)

/-- Hausdorff dimension upper bound `dimH (boundedPrefixAvgSet α) ≤ 1`. -/
theorem dimH_boundedPrefixAvgSet_le_one (α : ℝ) : dimH (boundedPrefixAvgSet α) ≤ 1 :=
  (dimH_mono (Set.subset_univ (boundedPrefixAvgSet α))).trans_eq Real.dimH_univ

/-- Hausdorff dimension upper bound `dimH (boundedPrefixAvgSetLe α) ≤ 1`. -/
theorem dimH_boundedPrefixAvgSetLe_le_one (α : ℝ) : dimH (boundedPrefixAvgSetLe α) ≤ 1 :=
  (dimH_mono (Set.subset_univ (boundedPrefixAvgSetLe α))).trans_eq Real.dimH_univ

/-- Hausdorff dimension upper bound `dimH (boundedLimsupAvgSet α) ≤ 1`. -/
theorem dimH_boundedLimsupAvgSet_le_one (α : ℝ) : dimH (boundedLimsupAvgSet α) ≤ 1 :=
  (dimH_mono (Set.subset_univ (boundedLimsupAvgSet α))).trans_eq Real.dimH_univ

/-- For `α ≤ 1`, no sequence of positive integers has strict prefix average `< α` at `n = 1`. -/
theorem boundedPrefixAvgSet_eq_empty_of_le_one {α : ℝ} (hα : α ≤ 1) :
    boundedPrefixAvgSet α = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨a, ha, hsum, _⟩ ↦ ?_
  have h1 := hsum 1 le_rfl; have ha1 : (1 : ℝ) ≤ a 1 := mod_cast ha 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at h1; linarith

/-- Vanishing Hausdorff dimension `dimH (boundedPrefixAvgSet α) = 0` for `α ≤ 1`. -/
theorem dimH_boundedPrefixAvgSet_of_le_one {α : ℝ} (hα : α ≤ 1) :
    dimH (boundedPrefixAvgSet α) = 0 := by
  rw [boundedPrefixAvgSet_eq_empty_of_le_one hα, dimH_empty]

/-- For `α < 1`, `boundedPrefixAvgSetLe α` is empty. -/
theorem boundedPrefixAvgSetLe_eq_empty_of_lt_one {α : ℝ} (hα : α < 1) :
    boundedPrefixAvgSetLe α = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨a, ha, hsum, _⟩ ↦ ?_
  have h1 := hsum 1 le_rfl; have ha1 : (1 : ℝ) ≤ a 1 := mod_cast ha 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at h1; linarith

/-- Vanishing Hausdorff dimension `dimH (boundedPrefixAvgSetLe α) = 0` for `α < 1`. -/
theorem dimH_boundedPrefixAvgSetLe_of_lt_one {α : ℝ} (hα : α < 1) :
    dimH (boundedPrefixAvgSetLe α) = 0 := by
  rw [boundedPrefixAvgSetLe_eq_empty_of_lt_one hα, dimH_empty]

/-- For `α ≤ 1`, no sequence of positive integers has asymptotic upper average `< α`. -/
theorem boundedLimsupAvgSet_eq_empty_of_le_one {α : ℝ} (hα : α ≤ 1) :
    boundedLimsupAvgSet α = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨a, ha, hlim, _⟩ ↦ ?_
  have hge : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    rw [one_le_div (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]; exact one_le_sum_Icc ha (n + 1)
  have hlim_ge := Filter.le_limsup_of_frequently_le (f := Filter.atTop)
    (Filter.Frequently.of_forall hge) (by isBoundedDefault)
  exact not_lt_of_ge ((show ENNReal.ofReal α ≤ 1 by simpa using ENNReal.ofReal_le_ofReal hα).trans
    hlim_ge) hlim

/-- Vanishing Hausdorff dimension `dimH (boundedLimsupAvgSet α) = 0` for `α ≤ 1`. -/
theorem dimH_boundedLimsupAvgSet_of_le_one {α : ℝ} (hα : α ≤ 1) :
    dimH (boundedLimsupAvgSet α) = 0 := by
  rw [boundedLimsupAvgSet_eq_empty_of_le_one hα, dimH_empty]

/-- At `α = 1`, `boundedPrefixAvgSetLe 1` is the singleton `{[0; 1, 1, …]}`. -/
theorem boundedPrefixAvgSetLe_one : boundedPrefixAvgSetLe 1 = {infEvalInt 0 (fun _ ↦ 1)} := by
  ext x; simp only [mem_boundedPrefixAvgSetLe_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, fun n _ ↦ by simp, hx⟩⟩
  rintro ⟨a, ha, hsum, rfl⟩
  refine infEvalInt_congr_pos 0 fun k hk ↦ ?_
  by_contra hne
  have hgt : 2 ≤ a k := by have := ha k hk; omega
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have h1 : (k : ℝ) = 1 + ∑ _i ∈ (Finset.Icc 1 k).erase k, (1 : ℝ) := by
    rw [Finset.add_sum_erase _ (fun _ ↦ (1 : ℝ)) hk_mem]; simp
  have h2 : (a k : ℝ) + ∑ i ∈ (Finset.Icc 1 k).erase k, (a i : ℝ) =
      ∑ i ∈ Finset.Icc 1 k, (a i : ℝ) :=
    Finset.add_sum_erase _ (fun i ↦ (a i : ℝ)) hk_mem
  have h3 : ∑ _i ∈ (Finset.Icc 1 k).erase k, (1 : ℝ) ≤
      ∑ i ∈ (Finset.Icc 1 k).erase k, (a i : ℝ) :=
    Finset.sum_le_sum fun i hi ↦ mod_cast ha i (Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2).1
  have hle := hsum k hk; have hak : (2 : ℝ) ≤ a k := mod_cast hgt; linarith

/-- At `α = 1`, `dimH (boundedPrefixAvgSetLe 1) = 0`. -/
theorem dimH_boundedPrefixAvgSetLe_one : dimH (boundedPrefixAvgSetLe 1) = 0 := by
  rw [boundedPrefixAvgSetLe_one, dimH_singleton]

/-- Strict vs. non-strict prefix-average sets differ at the threshold `α = 1`. -/
theorem boundedPrefixAvgSet_one_ne_le : boundedPrefixAvgSet 1 ≠ boundedPrefixAvgSetLe 1 := by
  rw [boundedPrefixAvgSet_eq_empty_of_le_one le_rfl, boundedPrefixAvgSetLe_one]
  exact (Set.singleton_nonempty _).ne_empty.symm

/-- For `1 < α`, `boundedPrefixAvgSet α` is nonempty, witnessed by `[0; 1, 1, …]`. -/
theorem boundedPrefixAvgSet_nonempty_of_one_lt {α : ℝ} (hα : 1 < α) :
    (boundedPrefixAvgSet α).Nonempty := by
  refine ⟨infEvalInt 0 (fun _ ↦ 1), fun _ ↦ 1, fun _ _ ↦ le_rfl, fun n hn ↦ ?_, rfl⟩
  simpa using lt_mul_of_one_lt_right (Nat.cast_pos.mpr hn) hα

/-- For `1 ≤ α`, `boundedPrefixAvgSetLe α` is nonempty, witnessed by `[0; 1, 1, …]`. -/
theorem boundedPrefixAvgSetLe_nonempty_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    (boundedPrefixAvgSetLe α).Nonempty :=
  ⟨infEvalInt 0 (fun _ ↦ 1), boundedPrefixAvgSetLe_mono hα
    (by rw [boundedPrefixAvgSetLe_one]; rfl)⟩

/-- For `1 < α`, `boundedLimsupAvgSet α` is nonempty, witnessed by `[0; 1, 1, …]`. -/
theorem boundedLimsupAvgSet_nonempty_of_one_lt {α : ℝ} (hα : 1 < α) :
    (boundedLimsupAvgSet α).Nonempty :=
  (boundedPrefixAvgSetLe_nonempty_of_one_le le_rfl).mono
    (boundedPrefixAvgSetLe_subset_limsup_of_lt hα)

/-- Set-level sharpness at `α = 2`: `[0; 1, 2, 2, …]` lies in `boundedPrefixAvgSet 2`
but not in `boundedLimsupAvgSet 2`. -/
theorem not_boundedPrefixAvgSet_subset_limsup_two :
    ¬ (boundedPrefixAvgSet 2 ⊆ boundedLimsupAvgSet 2) := by
  intro hsub
  let a : ℕ → ℕ := fun i ↦ if i = 1 then 1 else 2
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i _ ↦ by dsimp [a]; split_ifs <;> omega
  have hsum_eq : ∀ n, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (a i : ℝ) = 2 * (n : ℝ) - 1 := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simp [a]; ring
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      have hm2 : a (m + 2) = 2 := ite_eq_right_iff.mpr (by omega)
      push_cast [hm2]; ring
  have hmem : infEvalInt 0 a ∈ boundedPrefixAvgSet 2 :=
    ⟨a, ha, fun n hn ↦ by rw [hsum_eq n hn]; linarith, rfl⟩
  have hlim_mem := (mem_boundedLimsupAvgSet_iff_cfDigit.mp (hsub hmem)).2.2
  have hfn : (fun n : ℕ ↦ ENNReal.ofReal
        ((∑ i ∈ Finset.Icc 1 (n + 1), (cfDigit (infEvalInt 0 a) i : ℝ)) / ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ ENNReal.ofReal (2 - 1 / ((n : ℝ) + 1)) := by
    ext n; congr 1
    rw [sum_Icc_cfDigit_infEvalInt_zero ha, hsum_eq (n + 1) (by omega), Nat.cast_add, Nat.cast_one]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
  rw [hfn] at hlim_mem
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 - 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (ENNReal.ofReal 2)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [htend.limsup_eq] at hlim_mem; exact lt_irrefl _ hlim_mem

/-- Set-level sharpness at `α = 2`: `[0; 3, 1, 1, …]` lies in `boundedLimsupAvgSet 2`
but not in `boundedPrefixAvgSetLe 2`. -/
theorem not_boundedLimsupAvgSet_subset_le_two :
    ¬ (boundedLimsupAvgSet 2 ⊆ boundedPrefixAvgSetLe 2) := by
  intro hsub
  let a : ℕ → ℕ := fun i ↦ if i = 1 then 3 else 1
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i _ ↦ by dsimp [a]; split_ifs <;> omega
  have hsum_eq : ∀ n, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (a i : ℝ) = (n : ℝ) + 2 := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simp [a]; ring
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      have hm1 : a (m + 2) = 1 := ite_eq_right_iff.mpr (by omega)
      push_cast [hm1]; ring
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (ENNReal.ofReal 1)) := by
    have hfn : (fun n : ℕ ↦
          ENNReal.ofReal ((∑ i ∈ Finset.Icc 1 (n + 1), (a i : ℝ)) / ((n + 1 : ℕ) : ℝ))) =
        fun n : ℕ ↦ ENNReal.ofReal (1 + 2 * (1 / ((n : ℝ) + 1))) := by
      ext n; congr 1; rw [hsum_eq (n + 1) (by omega), Nat.cast_add, Nat.cast_one]
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hfn]; refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  have hmem : infEvalInt 0 a ∈ boundedLimsupAvgSet 2 := ⟨a, ha, htend.limsup_eq ▸
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num), rfl⟩
  have hle_mem := (mem_boundedPrefixAvgSetLe_iff_cfDigit.mp (hsub hmem)).2.2 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, cfDigit_infEvalInt_zero ha le_rfl,
    Nat.cast_one, one_mul] at hle_mem
  have ha1 : (a 1 : ℝ) = 3 := by norm_num [a]
  linarith

end BasicProperties

/-! ### Bi-Lipschitz Gauss-Branch Invariance -/

section BiLipschitzInvariance

private def prependOnes (k : ℕ) (a : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ if i ≤ k then 1 else a (i - k)

private lemma one_le_prependOnes {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ i, 1 ≤ i → 1 ≤ prependOnes k a i := fun i _ ↦ by
  dsimp [prependOnes]; split_ifs with h; · exact le_rfl
  · exact ha (i - k) (by omega)

private lemma infEvalInt_zero_prependOnes (k : ℕ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    infEvalInt 0 (prependOnes k a) = (gaussBranch 1)^[k] (infEvalInt 0 a) := by
  induction k with
  | zero =>
    exact infEvalInt_congr_pos 0 fun i hi ↦ by simp [prependOnes, show ¬ i ≤ 0 by omega]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih,
      infEvalInt_zero_eq_gaussBranch (one_le_prependOnes ha)]
    rw [show (prependOnes (k + 1) a 1 : ℝ) = 1 by simp [prependOnes]]
    congr 1; refine infEvalInt_congr_pos 0 fun i _ ↦ ?_
    simp only [prependOnes]; split_ifs <;> first | rfl | omega | (congr 1; omega)

private lemma sum_Icc_prependOnes_le (k : ℕ) (a : ℕ → ℕ) {n : ℕ} (hnk : n ≤ k) :
    ∑ i ∈ Finset.Icc 1 n, (prependOnes k a i : ℝ) = (n : ℝ) :=
  (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun i hi ↦ by
    simp [prependOnes, (Finset.mem_Icc.mp hi).2.trans hnk]).trans (by simp)

private lemma sum_Icc_prependOnes_add (k m : ℕ) (a : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (k + m), (prependOnes k a i : ℝ) =
      (k : ℝ) + ∑ j ∈ Finset.Icc 1 m, (a j : ℝ) := by
  induction m with
  | zero =>
    simp only [add_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    exact sum_Icc_prependOnes_le k a le_rfl
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega), add_assoc]
    congr 2
    simp [prependOnes, show ¬ (k + m + 1 ≤ k) by omega, show k + m + 1 - k = m + 1 by omega]

private noncomputable def gaussBranchOneIcc (z : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨gaussBranch 1 z.val, by
    rw [gaussBranch_eq_inv]; have hz0 := z.property.1; have hz1 := z.property.2
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩

private lemma coe_iterate_gaussBranchOneIcc (m : ℕ) (z : Set.Icc (0 : ℝ) 1) :
    ((gaussBranchOneIcc^[m] z : Set.Icc (0 : ℝ) 1) : ℝ) = (gaussBranch 1)^[m] z.val := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

private lemma antilipschitzWith_gaussBranchOneIcc : AntilipschitzWith 4 gaussBranchOneIcc := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  change |x.val - y.val| ≤ (4 : ℝ≥0) * |gaussBranch 1 x.val - gaussBranch 1 y.val|
  rw [NNReal.coe_ofNat, gaussBranch_eq_inv, gaussBranch_eq_inv]
  have hx0 := x.property.1; have hx1 := x.property.2; have hy0 := y.property.1; have hy1 :=
      y.property.2
  have h1x : 0 < 1 + x.val := by linarith
  have h1y : 0 < 1 + y.val := by linarith
  have hdiff : (1 + x.val)⁻¹ - (1 + y.val)⁻¹ = (y.val - x.val) / ((1 + x.val) * (1 + y.val)) := by
    field_simp; ring
  rw [hdiff, abs_div, abs_sub_comm y.val x.val, abs_of_pos (mul_pos h1x h1y)]
  have hprod : (1 + x.val) * (1 + y.val) ≤ 4 := by nlinarith
  calc
    |x.val - y.val| = |x.val - y.val| / ((1 + x.val) * (1 + y.val)) * ((1 + x.val) * (1 +
        y.val)) := by field_simp
    _ ≤ |x.val - y.val| / ((1 + x.val) * (1 + y.val)) * 4 :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 * (|x.val - y.val| / ((1 + x.val) * (1 + y.val))) := by ring

private lemma antilipschitzWith_iterate_gaussBranchOneIcc (m : ℕ) :
    AntilipschitzWith (4 ^ m) (gaussBranchOneIcc^[m]) := by
  induction m with
  | zero => simpa using AntilipschitzWith.id
  | succ m ih =>
    rw [pow_succ, Function.iterate_succ']
    exact antilipschitzWith_gaussBranchOneIcc.comp ih

private lemma dimH_le_dimH_image_iterate_gaussBranch_one {s : Set ℝ} (hs : s ⊆ Set.Icc 0 1)
    (m : ℕ) : dimH s ≤ dimH ((gaussBranch 1)^[m] '' s) := by
  let s' : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' s
  let f : Set.Icc (0 : ℝ) 1 → ℝ := Subtype.val ∘ gaussBranchOneIcc^[m]
  have hf : AntilipschitzWith (4 ^ m * 1) f :=
    isometry_subtypeVal.antilipschitzWith.comp (antilipschitzWith_iterate_gaussBranchOneIcc m)
  have hs_eq : Subtype.val '' s' = s := by
    ext x; simp only [s', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right, and_iff_left_iff_imp]; exact fun hx ↦ hs hx
  have himg : f '' s' = (gaussBranch 1)^[m] '' s := by
    ext y; simp only [f, s', Function.comp_apply, coe_iterate_gaussBranchOneIcc, Set.mem_image,
      Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨x, _, hxs, hy⟩ ↦ ⟨x, hxs, hy⟩, fun ⟨x, hxs, hy⟩ ↦ ⟨x, hs hxs, hxs, hy⟩⟩
  rw [← himg]; nth_rw 1 [← hs_eq]; rw [isometry_subtypeVal.dimH_image]
  exact hf.le_dimH_image s'

/-- Prepending the digit `1` via `gaussBranch 1` maps `boundedPrefixAvgSetLe α` into
`boundedPrefixAvgSet α` whenever `1 < α`. -/
theorem gaussBranch_one_image_boundedPrefixAvgSetLe_subset {α : ℝ} (hα : 1 < α) :
    gaussBranch 1 '' boundedPrefixAvgSetLe α ⊆ boundedPrefixAvgSet α := by
  rintro _ ⟨x, ⟨a, ha, hsum, rfl⟩, rfl⟩
  refine ⟨prependOnes 1 a, one_le_prependOnes ha, fun n hn ↦ ?_,
    (infEvalInt_zero_prependOnes 1 ha).symm⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [sum_Icc_prependOnes_le 1 a le_rfl, Nat.cast_one]; linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    rw [sum_Icc_prependOnes_add 1 m a, Nat.cast_add, Nat.cast_one]
    have hmle := hsum m (by omega); linarith

/-- For `1 < α`, strict and non-strict bounded-prefix-average sets have equal Hausdorff
dimension. -/
theorem dimH_boundedPrefixAvgSet_eq_le {α : ℝ} (hα : 1 < α) :
    dimH (boundedPrefixAvgSet α) = dimH (boundedPrefixAvgSetLe α) := by
  refine le_antisymm (dimH_mono (boundedPrefixAvgSet_subset_le α)) ?_
  have hs : boundedPrefixAvgSetLe α ⊆ Set.Icc 0 1 :=
    (boundedPrefixAvgSetLe_subset_Ioo α).trans Set.Ioo_subset_Icc_self
  exact (dimH_le_dimH_image_iterate_gaussBranch_one hs 1).trans
    (dimH_mono (gaussBranch_one_image_boundedPrefixAvgSetLe_subset hα))

/-- Unconditional Hausdorff dimension equality `dimH (boundedPrefixAvgSet α) =
dimH (boundedPrefixAvgSetLe α)` for every real threshold `α`. -/
theorem dimH_boundedPrefixAvgSet_eq_dimH_le (α : ℝ) :
    dimH (boundedPrefixAvgSet α) = dimH (boundedPrefixAvgSetLe α) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [dimH_boundedPrefixAvgSet_of_le_one hlt.le, dimH_boundedPrefixAvgSetLe_of_lt_one hlt]
  · rw [dimH_boundedPrefixAvgSet_of_le_one le_rfl, dimH_boundedPrefixAvgSetLe_one]
  · exact dimH_boundedPrefixAvgSet_eq_le hgt

/-- Unconditional upper bound `dimH (boundedLimsupAvgSet α) ≤ dimH (boundedPrefixAvgSet α)`
proved by covering `boundedLimsupAvgSet α` countably with inverse images of
`boundedPrefixAvgSet α` under iterates of `gaussBranch 1`. -/
theorem dimH_boundedLimsupAvgSet_le (α : ℝ) :
    dimH (boundedLimsupAvgSet α) ≤ dimH (boundedPrefixAvgSet α) := by
  rcases le_or_gt α 1 with hle | hα
  · rw [dimH_boundedLimsupAvgSet_of_le_one hle]; exact zero_le
  · let S : ℕ → Set ℝ := fun m ↦
      { x ∈ Set.Icc (0 : ℝ) 1 | (gaussBranch 1)^[m + 1] x ∈ boundedPrefixAvgSet α }
    have hcov : boundedLimsupAvgSet α ⊆ ⋃ m : ℕ, S m := by
      rintro x ⟨a, ha, hlim, rfl⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_limsup_lt hlim (by isBoundedDefault))
      have htail : ∀ m, N + 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, (a i : ℝ) < (m : ℝ) * α := by
        intro m hm
        have hn := hN (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hn
        have hlt := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < α)).mp hn
        rwa [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m)), mul_comm] at hlt
      let B : ℝ := ∑ i ∈ Finset.Icc 1 N, (a i : ℝ)
      obtain ⟨M, hM⟩ := exists_nat_gt (B / (α - 1))
      have hB : B < ((M : ℝ) + 1) * (α - 1) := by
        have hM' : B < (M : ℝ) * (α - 1) := (div_lt_iff₀ (sub_pos.mpr hα)).mp hM
        linarith
      refine Set.mem_iUnion.mpr
        ⟨M, ⟨(infEvalInt_zero_pos ha).le, (infEvalInt_zero_lt_one ha).le⟩, ?_⟩
      rw [← infEvalInt_zero_prependOnes (M + 1) ha]
      refine ⟨prependOnes (M + 1) a, one_le_prependOnes ha, fun n hn ↦ ?_, rfl⟩
      rcases le_or_gt n (M + 1) with hnk | hnk
      · rw [sum_Icc_prependOnes_le (M + 1) a hnk]
        exact lt_mul_of_one_lt_right (Nat.cast_pos.mpr hn) hα
      · obtain ⟨m, rfl⟩ : ∃ m, n = (M + 1) + m := ⟨n - (M + 1), by omega⟩
        have hm1 : (1 : ℝ) ≤ m := mod_cast (show 1 ≤ m by omega)
        rw [sum_Icc_prependOnes_add (M + 1) m a]
        push_cast
        rcases le_or_gt m N with hmN | hmN
        · have hsub : ∑ j ∈ Finset.Icc 1 m, (a j : ℝ) ≤ B :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right hmN) fun _ _ _ ↦ Nat.cast_nonneg _
          nlinarith
        · have hlt := htail m (by omega)
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          nlinarith
    refine (dimH_mono hcov).trans ?_
    rw [dimH_iUnion]; refine iSup_le fun m ↦ ?_
    exact (dimH_le_dimH_image_iterate_gaussBranch_one (s := S m) (fun _ hx ↦ hx.1) (m + 1)).trans
      (dimH_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))

end BiLipschitzInvariance

/-! ### Cesaratto–Vallée Theorem and Asymptotic-Average Corollaries -/

section CesarattoVallee

private lemma dimH_boundedPrefixAvgSet_le_mul {L : ℕ} (hL : 1 ≤ L) {α β : ℝ}
    (hα : 1 < α) (hαβ : α < β) (hgap : (L : ℝ) * (β - α) < α - 1) :
    dimH (boundedPrefixAvgSet β) ≤
      ENNReal.ofReal (1 + 6 / (L : ℝ)) * dimH (boundedPrefixAvgSet α) := by
  have hβ : 1 < β := hα.trans hαβ
  rw [dimH_boundedPrefixAvgSet_eq_le hβ, boundedPrefixAvgSetLe_def, boundedPrefixAvgSet_def]
  exact dimH_prefixAvgLe_le_mul_dimH_prefixAvgLt hL hα hαβ hgap

private lemma continuousAt_toReal_dimH_boundedPrefixAvgSet {α₀ : ℝ} (hα₀ : 1 < α₀) :
    ContinuousAt (fun α : ℝ ↦ (dimH (boundedPrefixAvgSet α)).toReal) α₀ := by
  let F : ℝ → ℝ := fun α ↦ (dimH (boundedPrefixAvgSet α)).toReal
  have hF_nonneg : ∀ α : ℝ, 0 ≤ F α := fun _ ↦ ENNReal.toReal_nonneg
  have hF_le_one : ∀ α : ℝ, F α ≤ 1 := fun α ↦ by
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top (dimH_boundedPrefixAvgSet_le_one α)
    rwa [ENNReal.toReal_one] at hle
  have hF_mono : ∀ {γ δ : ℝ}, γ ≤ δ → F γ ≤ F δ := fun hγδ ↦
    ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (dimH_boundedPrefixAvgSet_le_one _))
      (dimH_boundedPrefixAvgSet_mono hγδ)
  have hF_mul : ∀ {L : ℕ}, 1 ≤ L → ∀ {γ δ : ℝ}, 1 < γ → γ < δ →
      (L : ℝ) * (δ - γ) < γ - 1 → F δ ≤ (1 + 6 / (L : ℝ)) * F γ := by
    intro L hL γ δ hγ hγδ hgap
    have hpos : (0 : ℝ) ≤ 1 + 6 / (L : ℝ) := by
      positivity
    have htop : ENNReal.ofReal (1 + 6 / (L : ℝ)) * dimH (boundedPrefixAvgSet γ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (dimH_boundedPrefixAvgSet_le_one γ))
    have hle := ENNReal.toReal_mono htop (dimH_boundedPrefixAvgSet_le_mul hL hγ hγδ hgap)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at hle
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  let L : ℕ := K + 1
  have hL : 1 ≤ L := Nat.succ_pos K
  have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL_ge_one
  have h6L : 6 / (L : ℝ) < ε := by
    have hK_mul : 6 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    have hKL : (K : ℝ) < (L : ℝ) := by
      dsimp [L]
      push_cast
      linarith
    have hL_mul : 6 < ε * (L : ℝ) := by
      nlinarith
    exact (div_lt_iff₀ hL_pos).mpr hL_mul
  let η : ℝ := (α₀ - 1) / (2 * ((L : ℝ) + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hη_eq : 2 * ((L : ℝ) + 1) * η = α₀ - 1 := by
    have hden : 2 * ((L : ℝ) + 1) ≠ 0 := by
      positivity
    dsimp [η]
    field_simp [hden]
  refine ⟨η, hη, fun {β} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  change |F β - F α₀| < ε
  have habs := abs_lt.mp hdist
  have h6L_nonneg : (0 : ℝ) ≤ 6 / (L : ℝ) := by
    positivity
  rcases lt_trichotomy β α₀ with hlt | rfl | hgt
  · have hβ1 : 1 < β := by
      nlinarith [habs.1]
    have hgap1 : (L : ℝ) * (α₀ - β) < β - 1 := by
      nlinarith [habs.1]
    have hup := hF_mul hL hβ1 hlt hgap1
    have hlo := hF_mono hlt.le
    have hprod : (6 / (L : ℝ)) * F β ≤ 6 / (L : ℝ) :=
      mul_le_of_le_one_right h6L_nonneg (hF_le_one β)
    refine abs_lt.mpr ⟨?_, ?_⟩
    · linarith
    · linarith
  · simp [hε]
  · have hgap2 : (L : ℝ) * (β - α₀) < α₀ - 1 := by
      nlinarith [habs.2]
    have hup := hF_mul hL hα₀ hgt hgap2
    have hlo := hF_mono hgt.le
    have hprod : (6 / (L : ℝ)) * F α₀ ≤ 6 / (L : ℝ) :=
      mul_le_of_le_one_right h6L_nonneg (hF_le_one α₀)
    refine abs_lt.mpr ⟨?_, ?_⟩
    · linarith
    · linarith

/-- Cesaratto and Vallée's theorem on continued fractions with bounded digit averages:
the Hausdorff dimension function `α ↦ dimH (boundedPrefixAvgSet α)` is continuous on `(1, ∞)`
and converges to `1` as `α → ∞`. -/
theorem cesaratto_vallee_dimH_boundedPrefixAvgSet :
    ContinuousOn (fun α : ℝ ↦ dimH (boundedPrefixAvgSet α)) (Set.Ioi 1) ∧
      Filter.Tendsto (fun α : ℝ ↦ dimH (boundedPrefixAvgSet α)) Filter.atTop (nhds 1) := by
  refine ⟨?_, ?_⟩
  · have hcont_real :
        ContinuousOn (fun α : ℝ ↦ (dimH (boundedPrefixAvgSet α)).toReal) (Set.Ioi 1) :=
      fun α hα ↦ (continuousAt_toReal_dimH_boundedPrefixAvgSet hα).continuousWithinAt
    have heq : (fun α : ℝ ↦ dimH (boundedPrefixAvgSet α)) =
        ENNReal.ofReal ∘ fun α : ℝ ↦ (dimH (boundedPrefixAvgSet α)).toReal := by
      ext α
      exact (ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (dimH_boundedPrefixAvgSet_le_one α))).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.comp_continuousOn hcont_real
  · have hfloor : Filter.Tendsto (fun α : ℝ ↦ ⌊α - 1⌋₊) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(M : ℝ) + 1, fun α hα ↦ ?_⟩
      refine Nat.le_floor ?_
      linarith
    have hlow_lim :
        Filter.Tendsto (fun α : ℝ ↦ dimH (boundedDigitSet ⌊α - 1⌋₊)) Filter.atTop (nhds 1) :=
      tendsto_dimH_boundedDigitSet_atTop.comp hfloor
    have hlow_le : ∀ᶠ α : ℝ in Filter.atTop,
        dimH (boundedDigitSet ⌊α - 1⌋₊) ≤ dimH (boundedPrefixAvgSet α) := by
      refine (Filter.eventually_ge_atTop (1 : ℝ)).mono fun α hα ↦ dimH_mono fun x hx ↦ ?_
      have hlt : ((⌊α - 1⌋₊ : ℕ) : ℝ) < α := by
        have hfl : ((⌊α - 1⌋₊ : ℕ) : ℝ) ≤ α - 1 := Nat.floor_le (sub_nonneg.mpr hα)
        linarith
      exact sum_Icc_lt_of_mem_boundedDigitSet hx hlt
    have hup_le : ∀ᶠ α : ℝ in Filter.atTop, dimH (boundedPrefixAvgSet α) ≤ 1 :=
      Filter.Eventually.of_forall dimH_boundedPrefixAvgSet_le_one
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow_le hup_le

/-- Continuity of `α ↦ dimH (boundedPrefixAvgSet α)` on `(1, ∞)`. -/
theorem continuousOn_dimH_boundedPrefixAvgSet :
    ContinuousOn (fun α : ℝ ↦ dimH (boundedPrefixAvgSet α)) (Set.Ioi 1) :=
  cesaratto_vallee_dimH_boundedPrefixAvgSet.1

/-- Full-dimension limit `dimH (boundedPrefixAvgSet α) → 1` as `α → ∞`. -/
theorem tendsto_dimH_boundedPrefixAvgSet_atTop :
    Filter.Tendsto (fun α : ℝ ↦ dimH (boundedPrefixAvgSet α)) Filter.atTop (nhds 1) :=
  cesaratto_vallee_dimH_boundedPrefixAvgSet.2

/-- Continuity of `α ↦ dimH (boundedPrefixAvgSetLe α)` on `(1, ∞)`. -/
theorem continuousOn_dimH_boundedPrefixAvgSetLe :
    ContinuousOn (fun α : ℝ ↦ dimH (boundedPrefixAvgSetLe α)) (Set.Ioi 1) :=
  continuousOn_dimH_boundedPrefixAvgSet.congr fun _ hα ↦
    (dimH_boundedPrefixAvgSet_eq_le hα).symm

/-- Full-dimension limit `dimH (boundedPrefixAvgSetLe α) → 1` as `α → ∞`. -/
theorem tendsto_dimH_boundedPrefixAvgSetLe_atTop :
    Filter.Tendsto (fun α : ℝ ↦ dimH (boundedPrefixAvgSetLe α)) Filter.atTop (nhds 1) := by
  simpa only [dimH_boundedPrefixAvgSet_eq_dimH_le] using tendsto_dimH_boundedPrefixAvgSet_atTop

/-- Equality of Hausdorff dimensions between `boundedLimsupAvgSet α` and
`boundedPrefixAvgSet α` for all `α`. -/
theorem dimH_boundedLimsupAvgSet_eq (α : ℝ) :
    dimH (boundedLimsupAvgSet α) = dimH (boundedPrefixAvgSet α) := by
  rcases le_or_gt α 1 with hle | hα
  · rw [dimH_boundedLimsupAvgSet_of_le_one hle, dimH_boundedPrefixAvgSet_of_le_one hle]
  · refine le_antisymm (dimH_boundedLimsupAvgSet_le α) ?_
    have hcont : ContinuousAt (fun β : ℝ ↦ dimH (boundedPrefixAvgSet β)) α :=
      continuousOn_dimH_boundedPrefixAvgSet.continuousAt (isOpen_Ioi.mem_nhds hα)
    have hβ : Filter.Tendsto (fun k : ℕ ↦ α - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds α) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto' (hcont.tendsto.comp hβ) fun k ↦
      dimH_mono (boundedPrefixAvgSet_subset_limsup_of_lt (sub_lt_self α (by positivity)))

/-- Equality of Hausdorff dimensions between `boundedLimsupAvgSet α` and
`boundedPrefixAvgSetLe α` for all `α`. -/
theorem dimH_boundedLimsupAvgSet_eq_le (α : ℝ) :
    dimH (boundedLimsupAvgSet α) = dimH (boundedPrefixAvgSetLe α) :=
  (dimH_boundedLimsupAvgSet_eq α).trans (dimH_boundedPrefixAvgSet_eq_dimH_le α)

/-- Continuity of `α ↦ dimH (boundedLimsupAvgSet α)` on `(1, ∞)`. -/
theorem continuousOn_dimH_boundedLimsupAvgSet :
    ContinuousOn (fun α : ℝ ↦ dimH (boundedLimsupAvgSet α)) (Set.Ioi 1) := by
  simpa only [dimH_boundedLimsupAvgSet_eq] using continuousOn_dimH_boundedPrefixAvgSet

/-- Full-dimension limit `dimH (boundedLimsupAvgSet α) → 1` as `α → ∞`. -/
theorem tendsto_dimH_boundedLimsupAvgSet_atTop :
    Filter.Tendsto (fun α : ℝ ↦ dimH (boundedLimsupAvgSet α)) Filter.atTop (nhds 1) := by
  simpa only [dimH_boundedLimsupAvgSet_eq] using tendsto_dimH_boundedPrefixAvgSet_atTop

end CesarattoVallee

end GenContFract
