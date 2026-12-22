module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Noiseless Non-Adaptive Group Testing, Per-Item Decoders, and Converse Bounds

Foundational information-theoretic and combinatorial framework for noiseless non-adaptive pooled
group testing on binary test matrices `X : Fin T → Fin n → Bool` and infection vectors
`u : Fin n → Bool`:

1. **Pooled outcomes (`groupTestOutcome`)**: disjunctive Boolean OR row-wise inner products,
   monotonicity, and OR linearity.
2. **Error probabilities & ensembles (`groupTestErrorProb`, `randomGroupTestErrorProb`)**:
   `PMF` / `Measure` error laws, finite-sum and integral formulas, Fubini swap, and
   derandomization.
3. **Per-item and COMP decoders (`IsPerItemDecoder`, `compScreen`, `itemTestCount`)**:
   column-local decoders, COMP zero false negatives, and masking characterization.
4. **Disjunct & separable designs (`defectiveCount`, `IsDisjunct`, `IsSeparable`)**: exact COMP
   recovery and separability for $k$-disjunct designs.
5. **Cardinality converse bounds & witnesses (`prob_groupTest_correct_le`,
   `le_groupTestErrorProb`, `exists_nontrivial_groupTesting_witness`)**: counting bounds and
   non-vacuity/sharpness witnesses.

## Main declarations

- `InformationTheory.groupTestOutcome`, `InformationTheory.groupTestOutcome_eq_true_iff`,
  `InformationTheory.groupTestOutcome_eq_false_iff`, `InformationTheory.groupTestOutcome_mono`,
  `InformationTheory.groupTestOutcome_or`, `InformationTheory.groupTestErrorProb`,
  `InformationTheory.groupTestErrorProb_eq_one_sub`, `InformationTheory.groupTestErrorProb_eq_sum`,
  `InformationTheory.groupTestErrorProb_eq_zero_iff`, `InformationTheory.randomGroupTestErrorProb`,
  `InformationTheory.randomGroupTestErrorProb_pure`,
  `InformationTheory.randomGroupTestErrorProb_eq_integral`,
  `InformationTheory.randomGroupTestErrorProb_eq_sum_swap`
- `InformationTheory.IsPerItemDecoder`, `InformationTheory.isPerItemDecoder_iff_exists_colFun`,
  `InformationTheory.compScreen`, `InformationTheory.isPerItemDecoder_compScreen`,
  `InformationTheory.compScreen_groupTestOutcome_of_infected`,
  `InformationTheory.compScreen_groupTestOutcome_eq_true_iff`,
  `InformationTheory.compScreen_groupTestOutcome_eq_true_iff_or`,
  `InformationTheory.compScreen_groupTestOutcome_eq_self_iff`, `InformationTheory.itemTestCount`
- `InformationTheory.defectiveCount`, `InformationTheory.IsDisjunct`,
  `InformationTheory.IsSeparable`, `InformationTheory.IsDisjunct.compScreen_eq_self`,
  `InformationTheory.IsDisjunct.isSeparable`, `InformationTheory.prob_groupTest_correct_le`,
  `InformationTheory.le_groupTestErrorProb`, `InformationTheory.card_le_two_pow_of_forall_eq`,
  `InformationTheory.one_sub_mul_card_le_two_pow`,
  `InformationTheory.exists_deterministic_groupTestMatrix`,
  `InformationTheory.randomGroupTestErrorProb_compScreen_le`,
  `InformationTheory.exists_compScreen_groupTestMatrix`,
  `InformationTheory.exists_nontrivial_groupTesting_witness`,
  `InformationTheory.exists_converse_equality_witness`,
  `InformationTheory.exists_compScreen_falsePositive_witness`

## References

* Aditya Narayan Ravi, Ilan Shomorony, *Fundamental Limits of Non-Adaptive Group Testing with
  Markovian Correlation*, arXiv:2501.12588 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Pooled group test outcomes -/

section Outcomes

/-- The noiseless pooled OR test outcome vector `y : Fin T → Bool` produced by testing infection
vector `u : Fin n → Bool` with binary test matrix `X : Fin T → Fin n → Bool`. -/
def groupTestOutcome {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool) (t : Fin T) :
    Bool :=
  decide (∃ i : Fin n, u i = true ∧ X t i = true)

/-- Definitional unfolding of `InformationTheory.groupTestOutcome`. -/
lemma groupTestOutcome_def {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool) :
    groupTestOutcome X u = fun t ↦ decide (∃ i : Fin n, u i = true ∧ X t i = true) := by rfl

/-- Pointwise evaluation of `InformationTheory.groupTestOutcome`. -/
lemma groupTestOutcome_apply {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool)
    (t : Fin T) :
    groupTestOutcome X u t = decide (∃ i : Fin n, u i = true ∧ X t i = true) := by rfl

/-- Test `t` is positive under `groupTestOutcome X u` iff some item `i` has `u i = true` and
`X t i = true`. -/
@[simp, grind =]
lemma groupTestOutcome_eq_true_iff {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool)
    (t : Fin T) :
    groupTestOutcome X u t = true ↔ ∃ i : Fin n, u i = true ∧ X t i = true := by
  rw [groupTestOutcome_apply, decide_eq_true_iff]

/-- Test `t` is negative under `groupTestOutcome X u` iff every infected item `i` (`u i = true`)
is excluded from test `t` (`X t i = false`). -/
@[simp, grind =]
lemma groupTestOutcome_eq_false_iff {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool)
    (t : Fin T) :
    groupTestOutcome X u t = false ↔ ∀ i : Fin n, u i = true → X t i = false := by
  simp [groupTestOutcome_apply]

/-- If item `i` is infected (`u i = true`) and included in test `t` (`X t i = true`), then test
`t` returns positive (`true`). -/
lemma groupTestOutcome_eq_true_of_and {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool)
    (t : Fin T) {i : Fin n} (hu : u i = true) (hX : X t i = true) :
    groupTestOutcome X u t = true :=
  (groupTestOutcome_eq_true_iff X u t).mpr ⟨i, hu, hX⟩

/-- With zero infected items, every test returns `false`. -/
@[simp]
lemma groupTestOutcome_const_false {T n : ℕ} (X : Fin T → Fin n → Bool) (t : Fin T) :
    groupTestOutcome X (fun _ ↦ false) t = false := by simp

/-- With the all-false test matrix, every test returns `false`. -/
@[simp]
lemma groupTestOutcome_zero_matrix {T n : ℕ} (u : Fin n → Bool) (t : Fin T) :
    groupTestOutcome (fun _ _ ↦ false) u t = false := by simp

/-- Monotonicity of pooled test outcomes in the infection vector `u`. -/
lemma groupTestOutcome_mono {T n : ℕ} (X : Fin T → Fin n → Bool) {u₁ u₂ : Fin n → Bool}
    (hsub : ∀ i : Fin n, u₁ i = true → u₂ i = true) {t : Fin T}
    (ht : groupTestOutcome X u₁ t = true) : groupTestOutcome X u₂ t = true := by
  obtain ⟨i, hi, hX⟩ := (groupTestOutcome_eq_true_iff X u₁ t).mp ht
  exact groupTestOutcome_eq_true_of_and X u₂ t (hsub i hi) hX

/-- Pooled test outcomes distribute over coordinatewise Boolean OR of infection vectors. -/
lemma groupTestOutcome_or {T n : ℕ} (X : Fin T → Fin n → Bool) (u₁ u₂ : Fin n → Bool)
    (t : Fin T) :
    groupTestOutcome X (fun i ↦ u₁ i || u₂ i) t =
      (groupTestOutcome X u₁ t || groupTestOutcome X u₂ t) := by
  apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, groupTestOutcome_eq_true_iff]; aesop

end Outcomes

/-! ### Decoding error probabilities and random matrix ensembles -/

section ErrorProbability

private lemma measureReal_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (s : Set α) :
    (μ.toMeasure).real s = ∑ a : α, s.indicator (fun a ↦ (μ a).toReal) a := by
  classical
  let sf : Finset α := Finset.univ.filter fun a ↦ a ∈ s
  have hsf : (sf : Set α) = s := by ext a; simp [sf]
  rw [← hsf, ← MeasureTheory.sum_measureReal_singleton (μ := μ.toMeasure) (s := sf),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ s <;> simp [ha, hsf, MeasureTheory.measureReal_def]

/-- The decoding error probability of decoder `g` on test matrix `X` under prior `μ`. -/
noncomputable def groupTestErrorProb {T n : ℕ} (μ : PMF (Fin n → Bool))
    (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) : ℝ :=
  (μ.toMeasure).real {u : Fin n → Bool | g X (groupTestOutcome X u) ≠ u}

/-- Definitional unfolding of `InformationTheory.groupTestErrorProb`. -/
lemma groupTestErrorProb_def {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g =
      (μ.toMeasure).real {u : Fin n → Bool | g X (groupTestOutcome X u) ≠ u} := by rfl

/-- Every group testing decoding error probability is nonnegative. -/
lemma groupTestErrorProb_nonneg {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    0 ≤ groupTestErrorProb μ X g := by
  rw [groupTestErrorProb_def]
  exact MeasureTheory.measureReal_nonneg

/-- Every group testing decoding error probability is at most `1`. -/
lemma groupTestErrorProb_le_one {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g ≤ 1 := by
  rw [groupTestErrorProb_def]
  exact MeasureTheory.measureReal_le_one

/-- Finite-sum representation of `groupTestErrorProb` over all infection vectors `u`. -/
lemma groupTestErrorProb_eq_sum {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g =
      ∑ u : Fin n → Bool, if g X (groupTestOutcome X u) = u then 0 else (μ u).toReal := by
  classical
  rw [groupTestErrorProb_def, measureReal_pmf_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : g X (groupTestOutcome X u) = u <;> simp [h]

/-- Indicator-sum representation of `groupTestErrorProb` over misdecoded infection vectors `u`. -/
lemma groupTestErrorProb_eq_sum_ne {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g =
      ∑ u : Fin n → Bool, if g X (groupTestOutcome X u) ≠ u then (μ u).toReal else 0 := by
  rw [groupTestErrorProb_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : g X (groupTestOutcome X u) = u <;> simp [h]

/-- Complementary representation of `groupTestErrorProb` as `1` minus exact-recovery probability. -/
lemma groupTestErrorProb_eq_one_sub {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g =
      1 - (μ.toMeasure).real {u : Fin n → Bool | g X (groupTestOutcome X u) = u} := by
  rw [groupTestErrorProb_eq_sum, measureReal_pmf_eq_sum]
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun u _ ↦
    show (if g X (groupTestOutcome X u) = u then (0 : ℝ) else (μ u).toReal) +
      ({u : Fin n → Bool | g X (groupTestOutcome X u) = u}).indicator (fun u ↦ (μ u).toReal) u =
      (μ u).toReal from by by_cases h : g X (groupTestOutcome X u) = u <;> simp [h]
  rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one] at h; linarith

/-- `groupTestErrorProb μ X g` vanishes iff `g X` recovers every infection vector in `μ.support`.
-/
@[simp]
lemma groupTestErrorProb_eq_zero_iff {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    groupTestErrorProb μ X g = 0 ↔
      ∀ u : Fin n → Bool, μ u ≠ 0 → g X (groupTestOutcome X u) = u := by
  classical
  rw [groupTestErrorProb_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]]
  refine ⟨fun h u hu ↦ ?_, fun h u _ ↦ ?_⟩
  · by_contra hne
    have hu0 : (μ u).toReal = 0 := by simpa [hne] using h u (Finset.mem_univ u)
    exact hu ((ENNReal.toReal_eq_zero_iff (μ u)).mp hu0 |>.resolve_right (μ.apply_ne_top u))
  · by_cases heq : g X (groupTestOutcome X u) = u
    · simp [heq]
    · have hzero : μ u = 0 := by by_contra hu; exact heq (h u hu)
      simp [heq, hzero]

/-- If `g X` recovers every infection vector `u`, then `groupTestErrorProb μ X g = 0`. -/
lemma groupTestErrorProb_eq_zero_of_forall {T n : ℕ} (μ : PMF (Fin n → Bool))
    (X : Fin T → Fin n → Bool) (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool))
    (h : ∀ u : Fin n → Bool, g X (groupTestOutcome X u) = u) :
    groupTestErrorProb μ X g = 0 := (groupTestErrorProb_eq_zero_iff μ X g).mpr fun u _ ↦ h u

/-- Ensemble-averaged decoding error probability of decoder `g` over test matrices `X ~ ν`. -/
noncomputable def randomGroupTestErrorProb {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) : ℝ :=
  ∑ X : Fin T → Fin n → Bool, (ν X).toReal * groupTestErrorProb μ X g

/-- Definitional unfolding of `InformationTheory.randomGroupTestErrorProb`. -/
lemma randomGroupTestErrorProb_def {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    randomGroupTestErrorProb μ ν g =
      ∑ X : Fin T → Fin n → Bool, (ν X).toReal * groupTestErrorProb μ X g := by rfl

/-- Every random-ensemble group testing error probability is nonnegative. -/
lemma randomGroupTestErrorProb_nonneg {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    0 ≤ randomGroupTestErrorProb μ ν g := by
  rw [randomGroupTestErrorProb_def]
  exact Finset.sum_nonneg fun X _ ↦
    mul_nonneg ENNReal.toReal_nonneg (groupTestErrorProb_nonneg μ X g)

/-- Every random-ensemble group testing error probability is at most `1`. -/
lemma randomGroupTestErrorProb_le_one {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    randomGroupTestErrorProb μ ν g ≤ 1 := by
  rw [randomGroupTestErrorProb_def]
  calc ∑ X : Fin T → Fin n → Bool, (ν X).toReal * groupTestErrorProb μ X g
      ≤ ∑ X : Fin T → Fin n → Bool, (ν X).toReal * 1 :=
        Finset.sum_le_sum fun X _ ↦
          mul_le_mul_of_nonneg_left (groupTestErrorProb_le_one μ X g) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- On a point-mass ensemble `PMF.pure X`, `randomGroupTestErrorProb` reduces to
`groupTestErrorProb μ X g`. -/
@[simp]
lemma randomGroupTestErrorProb_pure {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    randomGroupTestErrorProb μ (PMF.pure X) g = groupTestErrorProb μ X g := by
  classical
  rw [randomGroupTestErrorProb_def, Finset.sum_eq_single X (fun _ _ h ↦ by simp [h])
    (fun h ↦ False.elim (h (Finset.mem_univ X)))]
  simp

/-- Lebesgue-integral representation of `randomGroupTestErrorProb` with respect to `ν.toMeasure`.
-/
lemma randomGroupTestErrorProb_eq_integral {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    randomGroupTestErrorProb μ ν g = ∫ X, groupTestErrorProb μ X g ∂ν.toMeasure := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite),
    randomGroupTestErrorProb_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton ν X (measurableSet_singleton X),
    smul_eq_mul]

/-- Fubini swap expressing `randomGroupTestErrorProb` as the `μ`-expectation of the per-vector
ensemble failure probability. -/
lemma randomGroupTestErrorProb_eq_sum_swap {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    randomGroupTestErrorProb μ ν g =
      ∑ u : Fin n → Bool, (μ u).toReal *
        ∑ X : Fin T → Fin n → Bool,
          if g X (groupTestOutcome X u) = u then 0 else (ν X).toReal := by
  classical
  simp_rw [randomGroupTestErrorProb_def, groupTestErrorProb_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun X _ ↦ by
    by_cases h : g X (groupTestOutcome X u) = u <;> simp [h, mul_comm]

end ErrorProbability

/-! ### Per-item decoders and COMP screening -/

section PerItemDecoders

/-- A decoder `g` is a **per-item (column-local) decoder** if for every item `i`, `g X y i`
depends only on column `fun t ↦ X t i` and outcome vector `y`. -/
def IsPerItemDecoder {T n : ℕ}
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) : Prop :=
  ∀ (X₁ X₂ : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n),
    (∀ t : Fin T, X₁ t i = X₂ t i) → g X₁ y i = g X₂ y i

/-- Definitional unfolding of `InformationTheory.IsPerItemDecoder`. -/
lemma isPerItemDecoder_def {T n : ℕ}
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    IsPerItemDecoder g =
      (∀ (X₁ X₂ : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n),
        (∀ t : Fin T, X₁ t i = X₂ t i) → g X₁ y i = g X₂ y i) := by rfl

/-- Characterization of `InformationTheory.IsPerItemDecoder`. -/
@[simp, grind =]
lemma isPerItemDecoder_iff {T n : ℕ}
    {g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)} :
    IsPerItemDecoder g ↔
      ∀ (X₁ X₂ : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n),
        (∀ t : Fin T, X₁ t i = X₂ t i) → g X₁ y i = g X₂ y i := by rfl

/-- Congruence principle for per-item decoders when column `i` and outcome `y` agree. -/
lemma IsPerItemDecoder.congr {T n : ℕ}
    {g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)}
    (hg : IsPerItemDecoder g) {X₁ X₂ : Fin T → Fin n → Bool} {y₁ y₂ : Fin T → Bool}
    {i : Fin n} (hX : ∀ t : Fin T, X₁ t i = X₂ t i) (hy : y₁ = y₂) :
    g X₁ y₁ i = g X₂ y₂ i := hy ▸ hg X₁ X₂ y₁ i hX

/-- Factoring characterization: `g` is a per-item decoder iff `g X y i = φ i (fun t ↦ X t i) y`
for some family of local column decoders `φ`. -/
theorem isPerItemDecoder_iff_exists_colFun {T n : ℕ}
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    IsPerItemDecoder g ↔
      ∃ φ : Fin n → (Fin T → Bool) → (Fin T → Bool) → Bool,
        ∀ X y i, g X y i = φ i (fun t ↦ X t i) y := by
  refine ⟨fun hg ↦ ⟨fun i col y ↦ g (fun t _ ↦ col t) y i, fun X y i ↦ ?_⟩,
    fun ⟨φ, hφ⟩ X₁ X₂ y i hX ↦ ?_⟩
  · exact hg X (fun t _ ↦ X t i) y i fun _ ↦ rfl
  · rw [hφ X₁ y i, hφ X₂ y i, show (fun t ↦ X₁ t i) = fun t ↦ X₂ t i from funext hX]

/-- Combinatorial Orthogonal Matching Pursuit (**COMP**) initial screening decoder: declares item
`i` defective (`true`) iff no test `t` containing `i` (`X t i = true`) has `y t = false`. -/
def compScreen {T n : ℕ} (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) : Bool :=
  decide (∀ t : Fin T, ¬ (X t i = true ∧ y t = false))

/-- Definitional unfolding of `InformationTheory.compScreen`. -/
lemma compScreen_def {T n : ℕ} (X : Fin T → Fin n → Bool) (y : Fin T → Bool) :
    compScreen X y = fun i ↦ decide (∀ t : Fin T, ¬ (X t i = true ∧ y t = false)) := by rfl

/-- Pointwise evaluation of `InformationTheory.compScreen`. -/
lemma compScreen_apply {T n : ℕ} (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    compScreen X y i = decide (∀ t : Fin T, ¬ (X t i = true ∧ y t = false)) := by rfl

/-- `compScreen X y i` is `true` iff every test `t` containing item `i` has `y t = true`. -/
@[simp, grind =]
lemma compScreen_eq_true_iff {T n : ℕ} (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    compScreen X y i = true ↔ ∀ t : Fin T, X t i = true → y t = true := by simp [compScreen_apply]

/-- `compScreen X y i` is `false` iff some test `t` has `X t i = true` and `y t = false`. -/
@[simp, grind =]
lemma compScreen_eq_false_iff {T n : ℕ} (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    compScreen X y i = false ↔ ∃ t : Fin T, X t i = true ∧ y t = false := by
  simp [compScreen_apply]

/-- COMP screening `compScreen` is a per-item decoder. -/
lemma isPerItemDecoder_compScreen {T n : ℕ} :
    IsPerItemDecoder (compScreen (T := T) (n := n)) := fun _ _ _ _ hX ↦
  Bool.eq_iff_iff.mpr (by simp [hX])

/-- **Zero false negatives of COMP**: every infected item `i` (`u i = true`) is marked `true` by
`compScreen` on noiseless pooled outcomes. -/
theorem compScreen_groupTestOutcome_of_infected {T n : ℕ} (X : Fin T → Fin n → Bool)
    (u : Fin n → Bool) {i : Fin n} (hu : u i = true) :
    compScreen X (groupTestOutcome X u) i = true :=
  (compScreen_eq_true_iff X _ i).mpr fun t hX ↦ groupTestOutcome_eq_true_of_and X u t hu hX

/-- Exact characterization of COMP output: `compScreen X (groupTestOutcome X u) i = true` iff
every test `t` containing item `i` also contains at least one infected item `j`. -/
theorem compScreen_groupTestOutcome_eq_true_iff {T n : ℕ} (X : Fin T → Fin n → Bool)
    (u : Fin n → Bool) (i : Fin n) :
    compScreen X (groupTestOutcome X u) i = true ↔
      ∀ t : Fin T, X t i = true → ∃ j : Fin n, u j = true ∧ X t j = true := by simp

/-- Disjunctive characterization of COMP output: `compScreen X (groupTestOutcome X u) i = true` iff
either `u i = true` or every test containing `i` is masked by some other infected item `j ≠ i`. -/
theorem compScreen_groupTestOutcome_eq_true_iff_or {T n : ℕ} (X : Fin T → Fin n → Bool)
    (u : Fin n → Bool) (i : Fin n) :
    compScreen X (groupTestOutcome X u) i = true ↔
      u i = true ∨ ∀ t : Fin T, X t i = true → ∃ j : Fin n, j ≠ i ∧ u j = true ∧ X t j = true := by
  rw [compScreen_groupTestOutcome_eq_true_iff]
  cases hu : u i
  · simp only [Bool.false_eq_true, false_or]
    refine forall₂_congr fun t _ ↦ exists_congr fun j ↦ ?_
    exact ⟨fun ⟨hj, hX⟩ ↦ ⟨fun hji ↦ by subst hji; simp [hu] at hj, hj, hX⟩,
      fun ⟨_, hj, hX⟩ ↦ ⟨hj, hX⟩⟩
  · simp only [true_or, iff_true]; exact fun t hX ↦ ⟨i, hu, hX⟩

/-- Exact recovery criterion for COMP on infection vector `u`. -/
theorem compScreen_groupTestOutcome_eq_self_iff {T n : ℕ} (X : Fin T → Fin n → Bool)
    (u : Fin n → Bool) :
    compScreen X (groupTestOutcome X u) = u ↔
      ∀ i : Fin n, u i = false →
        ∃ t : Fin T, X t i = true ∧ ∀ j : Fin n, u j = true → X t j = false := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  cases hu : u i
  · simp [compScreen_eq_false_iff, groupTestOutcome_eq_false_iff]
  · simp [compScreen_groupTestOutcome_of_infected X u hu]

/-- COMP fails to recover `u` iff it produces at least one false positive `i`. -/
theorem compScreen_groupTestOutcome_ne_iff {T n : ℕ} (X : Fin T → Fin n → Bool)
    (u : Fin n → Bool) :
    compScreen X (groupTestOutcome X u) ≠ u ↔
      ∃ i : Fin n, u i = false ∧ compScreen X (groupTestOutcome X u) i = true := by
  rw [ne_eq, funext_iff, not_forall]; refine exists_congr fun i ↦ ?_
  cases hu : u i
  · simp
  · simp [compScreen_groupTestOutcome_of_infected X u hu]

/-- The number of tests in test matrix `X : Fin T → Fin n → Bool` that include item `i : Fin n`.
-/
def itemTestCount {T n : ℕ} (X : Fin T → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ X t i = true).card

/-- Definitional unfolding of `InformationTheory.itemTestCount`. -/
lemma itemTestCount_def {T n : ℕ} (X : Fin T → Fin n → Bool) (i : Fin n) :
    itemTestCount X i = (Finset.univ.filter fun t : Fin T ↦ X t i = true).card := by rfl

/-- Evaluation formula for `InformationTheory.itemTestCount`. -/
@[simp, grind =]
lemma itemTestCount_apply {T n : ℕ} (X : Fin T → Fin n → Bool) (i : Fin n) :
    itemTestCount X i = (Finset.univ.filter fun t : Fin T ↦ X t i = true).card := by rfl

/-- Every item participates in at most `T` tests. -/
lemma itemTestCount_le {T n : ℕ} (X : Fin T → Fin n → Bool) (i : Fin n) :
    itemTestCount X i ≤ T := by
  rw [itemTestCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin T)

end PerItemDecoders

/-! ### Disjunct and separable designs -/

section DisjunctAndSeparable

/-- The number of defective items in infection vector `u : Fin n → Bool` (its Hamming weight). -/
def defectiveCount {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ u i = true).card

/-- Definitional unfolding of `InformationTheory.defectiveCount`. -/
lemma defectiveCount_def {n : ℕ} (u : Fin n → Bool) :
    defectiveCount u = (Finset.univ.filter fun i : Fin n ↦ u i = true).card := by rfl

/-- Evaluation formula for `InformationTheory.defectiveCount`. -/
@[simp, grind =]
lemma defectiveCount_apply {n : ℕ} (u : Fin n → Bool) :
    defectiveCount u = (Finset.univ.filter fun i : Fin n ↦ u i = true).card := by rfl

/-- Every infection vector on `n` items has at most `n` defective items. -/
lemma defectiveCount_le {n : ℕ} (u : Fin n → Bool) : defectiveCount u ≤ n := by
  rw [defectiveCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- A test matrix `X` is **`k`-disjunct** if for every subset `K` of at most `k` items and every
item `i ∉ K`, some test `t` contains `i` and is disjoint from `K`. -/
def IsDisjunct {T n : ℕ} (k : ℕ) (X : Fin T → Fin n → Bool) : Prop :=
  ∀ (K : Finset (Fin n)), K.card ≤ k → ∀ i : Fin n, i ∉ K →
    ∃ t : Fin T, X t i = true ∧ ∀ j ∈ K, X t j = false

/-- Definitional unfolding of `InformationTheory.IsDisjunct`. -/
lemma isDisjunct_def {T n : ℕ} (k : ℕ) (X : Fin T → Fin n → Bool) :
    IsDisjunct k X = (∀ (K : Finset (Fin n)), K.card ≤ k → ∀ i : Fin n, i ∉ K →
      ∃ t : Fin T, X t i = true ∧ ∀ j ∈ K, X t j = false) := by rfl

/-- Characterization of `InformationTheory.IsDisjunct`. -/
@[simp, grind =]
lemma isDisjunct_iff {T n : ℕ} {k : ℕ} {X : Fin T → Fin n → Bool} :
    IsDisjunct k X ↔ ∀ (K : Finset (Fin n)), K.card ≤ k → ∀ i : Fin n, i ∉ K →
      ∃ t : Fin T, X t i = true ∧ ∀ j ∈ K, X t j = false := by rfl

/-- A test matrix `X` is **`k`-separable** if distinct infection vectors with at most `k`
defective items produce distinct pooled outcome vectors. -/
def IsSeparable {T n : ℕ} (k : ℕ) (X : Fin T → Fin n → Bool) : Prop :=
  ∀ (u₁ u₂ : Fin n → Bool), defectiveCount u₁ ≤ k → defectiveCount u₂ ≤ k →
    groupTestOutcome X u₁ = groupTestOutcome X u₂ → u₁ = u₂

/-- Definitional unfolding of `InformationTheory.IsSeparable`. -/
lemma isSeparable_def {T n : ℕ} (k : ℕ) (X : Fin T → Fin n → Bool) :
    IsSeparable k X = (∀ (u₁ u₂ : Fin n → Bool), defectiveCount u₁ ≤ k → defectiveCount u₂ ≤ k →
      groupTestOutcome X u₁ = groupTestOutcome X u₂ → u₁ = u₂) := by rfl

/-- Characterization of `InformationTheory.IsSeparable`. -/
@[simp, grind =]
lemma isSeparable_iff {T n : ℕ} {k : ℕ} {X : Fin T → Fin n → Bool} :
    IsSeparable k X ↔ ∀ (u₁ u₂ : Fin n → Bool), defectiveCount u₁ ≤ k → defectiveCount u₂ ≤ k →
      groupTestOutcome X u₁ = groupTestOutcome X u₂ → u₁ = u₂ := by rfl

/-- **Exact COMP recovery for `k`-disjunct matrices**: if `X` is `k`-disjunct and
`defectiveCount u ≤ k`, then `compScreen X (groupTestOutcome X u) = u`. -/
theorem IsDisjunct.compScreen_eq_self {T n k : ℕ} {X : Fin T → Fin n → Bool}
    (hX : IsDisjunct k X) {u : Fin n → Bool} (hu : defectiveCount u ≤ k) :
    compScreen X (groupTestOutcome X u) = u := by
  rw [compScreen_groupTestOutcome_eq_self_iff]
  intro i hi
  obtain ⟨t, hti, htj⟩ := hX (Finset.univ.filter fun j ↦ u j = true) hu i (by simp [hi])
  exact ⟨t, hti, fun j hj ↦ htj j (by simp [hj])⟩

/-- Every `k`-disjunct test matrix is `k`-separable. -/
theorem IsDisjunct.isSeparable {T n k : ℕ} {X : Fin T → Fin n → Bool}
    (hX : IsDisjunct k X) : IsSeparable k X := fun u₁ u₂ hu₁ hu₂ heq ↦ by
  rw [← hX.compScreen_eq_self hu₁, ← hX.compScreen_eq_self hu₂, heq]

/-- If `X` is `k`-disjunct and `μ` is supported on `{u | defectiveCount u ≤ k}`, then
`groupTestErrorProb μ X compScreen = 0`. -/
theorem IsDisjunct.groupTestErrorProb_compScreen_eq_zero {T n k : ℕ} {X : Fin T → Fin n → Bool}
    (hX : IsDisjunct k X) (μ : PMF (Fin n → Bool))
    (hμ : ∀ u : Fin n → Bool, μ u ≠ 0 → defectiveCount u ≤ k) :
    groupTestErrorProb μ X compScreen = 0 :=
  (groupTestErrorProb_eq_zero_iff μ X compScreen).mpr fun u hu ↦ hX.compScreen_eq_self (hμ u hu)

end DisjunctAndSeparable

/-! ### Information-theoretic cardinality converse bounds -/

section ConverseBounds

/-- **Information-theoretic decoding-cardinality converse bound**: for any prior `μ`, test matrix
`X`, decoder `g`, finite set `S : Finset (Fin n → Bool)`, and `c ≥ 0` with `(μ u).toReal ≤ c` on
`S`, `(μ.toMeasure).real {u | g (groupTestOutcome X u) = u} ≤
(μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ T * c`. -/
theorem prob_groupTest_correct_le {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Bool) → (Fin n → Bool)) (S : Finset (Fin n → Bool)) (c : ℝ) (hc : 0 ≤ c)
    (hSc : ∀ u ∈ S, (μ u).toReal ≤ c) :
    (μ.toMeasure).real {u | g (groupTestOutcome X u) = u} ≤
      (μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ T * c := by
  classical
  let A : Finset (Fin n → Bool) := S.filter fun u ↦ g (groupTestOutcome X u) = u
  have hsub : {u | g (groupTestOutcome X u) = u} ⊆ {u | u ∉ S} ∪ (A : Set (Fin n → Bool)) :=
    fun u hu ↦ by
      by_cases huS : u ∈ S
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨huS, hu⟩))
      · exact Or.inl huS
  have hinj : Set.InjOn (groupTestOutcome X) (A : Set (Fin n → Bool)) :=
    fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rw [← (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2,
        ← (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2, heq]
  have hcard : A.card ≤ 2 ^ T := by
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_le_card_of_injOn (groupTestOutcome X)
        (fun u _ ↦ Finset.mem_univ (groupTestOutcome X u)) hinj
  have hmeasA : (μ.toMeasure).real (A : Set (Fin n → Bool)) ≤ (2 : ℝ) ^ T * c := by
    rw [measureReal_pmf_eq_sum, ← Finset.sum_subset (Finset.subset_univ A)
      fun u _ hu ↦ Set.indicator_of_notMem hu _]
    calc
      (∑ u ∈ A, (A : Set (Fin n → Bool)).indicator (fun u ↦ (μ u).toReal) u)
        = ∑ u ∈ A, (μ u).toReal := Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem hu _
      _ ≤ ∑ _ ∈ A, c := Finset.sum_le_sum fun u hu ↦ hSc u (Finset.mem_filter.mp hu).1
      _ = (A.card : ℝ) * c := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ T * c := by gcongr; exact_mod_cast hcard
  calc
    (μ.toMeasure).real {u | g (groupTestOutcome X u) = u}
      ≤ (μ.toMeasure).real ({u | u ∉ S} ∪ (A : Set (Fin n → Bool))) :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ (μ.toMeasure).real {u | u ∉ S} + (μ.toMeasure).real (A : Set (Fin n → Bool)) :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ (μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ T * c := by gcongr

/-- Nonempty-set variant of `prob_groupTest_correct_le`. -/
theorem prob_groupTest_correct_le_of_nonempty {T n : ℕ} (μ : PMF (Fin n → Bool))
    (X : Fin T → Fin n → Bool) (g : (Fin T → Bool) → (Fin n → Bool))
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (c : ℝ) (hSc : ∀ u ∈ S, (μ u).toReal ≤ c) :
    (μ.toMeasure).real {u | g (groupTestOutcome X u) = u} ≤
      (μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ T * c :=
  prob_groupTest_correct_le μ X g S c (ENNReal.toReal_nonneg.trans (hSc hS.choose hS.choose_spec))
    hSc

/-- **Information-theoretic error probability converse bound**: under the hypotheses of
`prob_groupTest_correct_le`, `1 - (μ.toMeasure).real {u | u ∉ S} - (2 : ℝ) ^ T * c ≤
groupTestErrorProb μ X (fun _ ↦ g)`. -/
theorem le_groupTestErrorProb {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Bool) → (Fin n → Bool)) (S : Finset (Fin n → Bool)) (c : ℝ) (hc : 0 ≤ c)
    (hSc : ∀ u ∈ S, (μ u).toReal ≤ c) :
    1 - (μ.toMeasure).real {u | u ∉ S} - (2 : ℝ) ^ T * c ≤
      groupTestErrorProb μ X (fun _ ↦ g) := by
  have hcorr := prob_groupTest_correct_le μ X g S c hc hSc
  rw [groupTestErrorProb_eq_one_sub]; linarith

/-- Nonempty-set variant of `le_groupTestErrorProb`. -/
theorem le_groupTestErrorProb_of_nonempty {T n : ℕ} (μ : PMF (Fin n → Bool))
    (X : Fin T → Fin n → Bool) (g : (Fin T → Bool) → (Fin n → Bool))
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (c : ℝ) (hSc : ∀ u ∈ S, (μ u).toReal ≤ c) :
    1 - (μ.toMeasure).real {u | u ∉ S} - (2 : ℝ) ^ T * c ≤
      groupTestErrorProb μ X (fun _ ↦ g) :=
  le_groupTestErrorProb μ X g S c (ENNReal.toReal_nonneg.trans (hSc hS.choose hS.choose_spec)) hSc

/-- **Combinatorial counting converse**: if `∀ u ∈ S, g (groupTestOutcome X u) = u`, then
`S.card ≤ 2 ^ T`. -/
theorem card_le_two_pow_of_forall_eq {T n : ℕ} (X : Fin T → Fin n → Bool)
    (g : (Fin T → Bool) → (Fin n → Bool)) (S : Finset (Fin n → Bool))
    (hS : ∀ u ∈ S, g (groupTestOutcome X u) = u) : S.card ≤ 2 ^ T := by
  have hinj : Set.InjOn (groupTestOutcome X) (S : Set (Fin n → Bool)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    rw [← hS u₁ (Finset.mem_coe.mp hu₁), ← hS u₂ (Finset.mem_coe.mp hu₂), heq]
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Finset.card_le_card_of_injOn (groupTestOutcome X)
      (fun u _ ↦ Finset.mem_univ (groupTestOutcome X u)) hinj

/-- **Strong converse for uniform priors**: if `μ` assigns zero mass outside `S` and at most
`(S.card : ℝ)⁻¹` on `S`, and `groupTestErrorProb μ X (fun _ ↦ g) ≤ ε`, then
`(1 - ε) * (S.card : ℝ) ≤ (2 : ℝ) ^ T`. -/
theorem one_sub_mul_card_le_two_pow {T n : ℕ} (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
    (g : (Fin T → Bool) → (Fin n → Bool)) (S : Finset (Fin n → Bool))
    (hsupp : ∀ u ∉ S, μ u = 0) (hmax : ∀ u ∈ S, (μ u).toReal ≤ (S.card : ℝ)⁻¹)
    {ε : ℝ} (herr : groupTestErrorProb μ X (fun _ ↦ g) ≤ ε) :
    (1 - ε) * (S.card : ℝ) ≤ (2 : ℝ) ^ T := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hout : (μ.toMeasure).real {u | u ∉ S} = 0 := by
      rw [measureReal_pmf_eq_sum]
      exact Finset.sum_eq_zero fun u _ ↦ by
        by_cases hu : u ∈ S
        · exact Set.indicator_of_notMem (not_not.mpr hu) _
        · rw [Set.indicator_of_mem hu]; simp [hsupp u hu]
    have hlow := le_groupTestErrorProb μ X g S (S.card : ℝ)⁻¹ (by positivity) hmax
    rw [hout, sub_zero] at hlow
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    calc
      (1 - ε) * (S.card : ℝ) ≤ ((2 : ℝ) ^ T * (S.card : ℝ)⁻¹) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hScard_pos.le
      _ = (2 : ℝ) ^ T := by field_simp [hScard_pos.ne']

end ConverseBounds

/-! ### Probabilistic-method derandomization and COMP union bounds -/

section ProbabilisticMethod

/-- **Probabilistic-method derandomization**: if `randomGroupTestErrorProb μ ν g ≤ ε`, then
there exists `X : Fin T → Fin n → Bool` with `groupTestErrorProb μ X g ≤ ε`. -/
theorem exists_deterministic_groupTestMatrix {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool))
    {ε : ℝ} (hε : randomGroupTestErrorProb μ ν g ≤ ε) :
    ∃ X : Fin T → Fin n → Bool, groupTestErrorProb μ X g ≤ ε := by
  rw [randomGroupTestErrorProb_def] at hε
  by_contra! hgt
  obtain ⟨X₀, hX₀⟩ := ν.support_nonempty
  have hsum_lt := Finset.sum_lt_sum
    (fun X _ ↦ mul_le_mul_of_nonneg_left (hgt X).le ENNReal.toReal_nonneg)
    ⟨X₀, Finset.mem_univ X₀,
      mul_lt_mul_of_pos_left (hgt X₀) (ENNReal.toReal_pos hX₀ (ν.apply_ne_top X₀))⟩
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum_lt
  exact hsum_lt.not_ge hε

/-- Strict-inequality variant of probabilistic-method derandomization. -/
theorem exists_deterministic_groupTestMatrix_of_lt {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool))
    {ε : ℝ} (hε : randomGroupTestErrorProb μ ν g < ε) :
    ∃ X : Fin T → Fin n → Bool, groupTestErrorProb μ X g < ε := by
  rw [randomGroupTestErrorProb_def] at hε
  by_contra! hle
  have hsum_ge : (∑ X : Fin T → Fin n → Bool, (ν X).toReal * ε) ≤
      ∑ X : Fin T → Fin n → Bool, (ν X).toReal * groupTestErrorProb μ X g :=
    Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hle X) ENNReal.toReal_nonneg
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum_ge
  exact hε.not_ge hsum_ge

/-- **COMP ensemble union bound**: expected COMP error probability is bounded by the
`μ`-expectation of the sum over uninfected items `i` of the false-positive probability under `ν`. -/
theorem randomGroupTestErrorProb_compScreen_le {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool)) :
    randomGroupTestErrorProb μ ν compScreen ≤
      ∑ u : Fin n → Bool, (μ u).toReal * ∑ i : Fin n,
        if u i = false then
          (ν.toMeasure).real {X : Fin T → Fin n → Bool |
            compScreen X (groupTestOutcome X u) i = true}
        else 0 := by
  classical
  rw [randomGroupTestErrorProb_eq_sum_swap]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  let fp : Fin n → (Fin T → Fin n → Bool) → ℝ := fun i X ↦
    if u i = false then
      {X' : Fin T → Fin n → Bool | compScreen X' (groupTestOutcome X' u) i = true}.indicator
        (fun X' ↦ (ν X').toReal) X
    else 0
  have hfp_nn : ∀ i X, 0 ≤ fp i X := fun i X ↦ by
    dsimp only [fp]; by_cases hi : u i = false
    · rw [ite_eq_left hi]; exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) X
    · rw [ite_eq_right hi]
  have hpoint : ∀ X : Fin T → Fin n → Bool,
      (if compScreen X (groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal) ≤
        ∑ i : Fin n, fp i X := fun X ↦ by
    by_cases heq : compScreen X (groupTestOutcome X u) = u
    · rw [ite_eq_left heq]; exact Finset.sum_nonneg fun i _ ↦ hfp_nn i X
    · rw [ite_eq_right heq]
      obtain ⟨i₀, hui₀, hci₀⟩ := (compScreen_groupTestOutcome_ne_iff X u).mp heq
      have hle := Finset.single_le_sum (fun i _ ↦ hfp_nn i X) (Finset.mem_univ i₀)
      dsimp only [fp] at hle; rwa [ite_eq_left hui₀, Set.indicator_of_mem hci₀] at hle
  calc
    (∑ X : Fin T → Fin n → Bool,
        if compScreen X (groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal)
      ≤ ∑ i : Fin n, ∑ X : Fin T → Fin n → Bool, fp i X :=
        (Finset.sum_le_sum fun X _ ↦ hpoint X).trans_eq Finset.sum_comm
    _ = ∑ i : Fin n, if u i = false then
          (ν.toMeasure).real {X : Fin T → Fin n → Bool |
            compScreen X (groupTestOutcome X u) i = true}
        else 0 := Finset.sum_congr rfl fun i _ ↦ by
          cases hui : u i <;> simp [fp, hui, measureReal_pmf_eq_sum]

/-- Existence of a deterministic test matrix `X` achieving at most the COMP union bound. -/
theorem exists_compScreen_groupTestMatrix {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool)) :
    ∃ X : Fin T → Fin n → Bool,
      groupTestErrorProb μ X compScreen ≤
        ∑ u : Fin n → Bool, (μ u).toReal * ∑ i : Fin n,
          if u i = false then
            (ν.toMeasure).real {X' : Fin T → Fin n → Bool |
              compScreen X' (groupTestOutcome X' u) i = true}
          else 0 :=
  exists_deterministic_groupTestMatrix μ ν compScreen (randomGroupTestErrorProb_compScreen_le μ ν)

end ProbabilisticMethod

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by simp [Finset.sum_ite_mem, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
      (ENNReal.natCast_ne_top S.card)])
    (fun _ ha ↦ ite_eq_right ha)

private lemma uniformFinsetPMF_apply_of_mem {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) {a : α} (ha : a ∈ S) :
    uniformFinsetPMF S hS a = (S.card : ℝ≥0∞)⁻¹ := by simp [uniformFinsetPMF, ha]

private lemma uniformFinsetPMF_apply_of_notMem {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) {a : α} (ha : a ∉ S) :
    uniformFinsetPMF S hS a = 0 := by simp [uniformFinsetPMF, ha]

private def spernerFourSixMatrix : Fin 4 → Fin 6 → Bool
  | 0, 0 | 1, 0 | 0, 1 | 2, 1 | 0, 2 | 3, 2 => true
  | 1, 3 | 2, 3 | 1, 4 | 3, 4 | 2, 5 | 3, 5 => true
  | _, _ => false

private lemma spernerFourSixMatrix_isDisjunct : IsDisjunct 1 spernerFourSixMatrix := by
  intro K hK i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; fin_cases i <;> decide
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_singleton_self j)
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- **Non-vacuity witness**: there exist `1 ≤ T < n` (`T = 4`, `n = 6`), a 7-point uniform prior
`μ` on weight-`≤ 1` infection vectors, and a pooled test matrix `X` such that `compScreen` is a
per-item decoder achieving `groupTestErrorProb μ X compScreen = 0`. -/
theorem exists_nontrivial_groupTesting_witness :
    ∃ (T n : ℕ) (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool),
      1 ≤ T ∧ T < n ∧ IsPerItemDecoder (compScreen (T := T) (n := n)) ∧
        groupTestErrorProb μ X compScreen = 0 := by
  let S : Finset (Fin 6 → Bool) := Finset.univ.filter fun u ↦ defectiveCount u ≤ 1
  have hS : S.Nonempty := ⟨fun _ ↦ false, by decide⟩
  refine ⟨4, 6, uniformFinsetPMF S hS, spernerFourSixMatrix, by decide, by decide,
    isPerItemDecoder_compScreen, ?_⟩
  refine spernerFourSixMatrix_isDisjunct.groupTestErrorProb_compScreen_eq_zero _ fun u hu ↦ ?_
  by_contra hnot
  exact hu (uniformFinsetPMF_apply_of_notMem hS fun h ↦ hnot (Finset.mem_filter.mp h).2)

/-- **Sharpness witness for the cardinality converse**: with `T = 2` tests on `n = 3` items and
the uniform prior `μ` on the `4 = 2^2` infection vectors of weight `≤ 1`, there exist `X` and `g`
achieving equality `1 = (μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ 2 * (1 / 4)` with zero error.
-/
theorem exists_converse_equality_witness :
    ∃ (T n : ℕ) (μ : PMF (Fin n → Bool)) (X : Fin T → Fin n → Bool)
      (g : (Fin T → Bool) → (Fin n → Bool)) (S : Finset (Fin n → Bool)),
      1 ≤ T ∧ T < n ∧ S.card = 2 ^ T ∧ (∀ u ∈ S, (μ u).toReal ≤ (1 / 4 : ℝ)) ∧
        (μ.toMeasure).real {u | g (groupTestOutcome X u) = u} =
          (μ.toMeasure).real {u | u ∉ S} + (2 : ℝ) ^ T * (1 / 4 : ℝ) ∧
        groupTestErrorProb μ X (fun _ ↦ g) = 0 := by
  let S : Finset (Fin 3 → Bool) := Finset.univ.filter fun u ↦ defectiveCount u ≤ 1
  have hS : S.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have hScard : S.card = 4 := by decide
  let μ : PMF (Fin 3 → Bool) := uniformFinsetPMF S hS
  let X : Fin 2 → Fin 3 → Bool := fun t i ↦ decide (t.val = 0 ∧ i.val ≠ 1 ∨ t.val = 1 ∧ i.val ≠ 0)
  let g : (Fin 2 → Bool) → (Fin 3 → Bool) := fun y i ↦ match y 0, y 1 with
    | false, false => false | true, false => decide (i = 0)
    | false, true => decide (i = 1) | true, true => decide (i = 2)
  have hrec : ∀ u ∈ S, g (groupTestOutcome X u) = u := by
    intro u hu
    have hu' : defectiveCount u ≤ 1 := (Finset.mem_filter.mp hu).2
    revert hu'
    decide +revert
  have herr : groupTestErrorProb μ X (fun _ ↦ g) = 0 :=
    (groupTestErrorProb_eq_zero_iff μ X _).mpr fun u hu ↦
      by_cases (fun h ↦ hrec u h) fun h ↦ False.elim (hu (uniformFinsetPMF_apply_of_notMem hS h))
  have hout : (μ.toMeasure).real {u | u ∉ S} = 0 := by
    rw [measureReal_pmf_eq_sum]
    exact Finset.sum_eq_zero fun u _ ↦ by
      by_cases hu : u ∈ S
      · exact Set.indicator_of_notMem (not_not.mpr hu) _
      · rw [Set.indicator_of_mem hu, uniformFinsetPMF_apply_of_notMem hS hu, ENNReal.toReal_zero]
  refine ⟨2, 3, μ, X, g, S, by decide, by decide, hScard, fun u hu ↦ ?_, ?_, herr⟩
  · rw [uniformFinsetPMF_apply_of_mem hS hu, hScard]; norm_num
  · have h1 := groupTestErrorProb_eq_one_sub μ X (fun _ ↦ g); rw [hout]; linarith

/-- **False-positive witness for COMP**: `compScreen` can incur false positives on non-disjunct
matrices. -/
theorem exists_compScreen_falsePositive_witness :
    ∃ (T n : ℕ) (X : Fin T → Fin n → Bool) (u : Fin n → Bool) (i : Fin n),
      u i = false ∧ compScreen X (groupTestOutcome X u) i = true := by
  refine ⟨4, 6, spernerFourSixMatrix, fun i ↦ decide (i.val < 3), 3, rfl, ?_⟩
  rw [compScreen_groupTestOutcome_eq_true_iff]
  decide

end Witnesses

end InformationTheory

end
