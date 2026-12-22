module

public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Mondrian and Exchangeable Split Conformal Prediction

Distribution-free finite-sample conditional coverage for Mondrian conformal prediction across
feature-label groups and the bridge from full coordinate exchangeability to split conformal
marginal coverage under standard Lean axioms, following V. Vovk, D. Lindsay, I. Nouretdinov, and
A. Gammerman, *Mondrian confidence machine* (2003), and A. N. Angelopoulos, R. F. Barber, and
S. Bates, *Theoretical foundations of conformal prediction*, Sections 3.2 and 4.2 (Theorem 4.11).

## Main declarations (`Statistics.*`)

- `Statistics.finsetConformalQuantile`, `Statistics.finsetConformalQuantile_def`,
  `Statistics.finsetConformalQuantile_eq_weightedConformalQuantile_of_equiv`,
  `Statistics.finsetConformalQuantile_empty`, `Statistics.finsetConformalQuantile_univ`,
  `Statistics.finsetConformalQuantile_le_iff`, `Statistics.finsetConformalQuantile_le_iff_div`,
  `Statistics.coe_le_finsetConformalQuantile_iff`,
  `Statistics.finsetConformalQuantile_toReal_nonneg`:
  order-invariant finite-subset empirical conformal quantile and its exact empirical CDF
  threshold characterization.
- `Statistics.mondrianGroupIndices`, `Statistics.mondrianConformalQuantile`,
  `Statistics.mondrianConformalQuantileReal`, `Statistics.mondrianConformalSet`,
  `Statistics.mondrianConformalSetReal`, `Statistics.mem_mondrianConformalSet_iff`,
  `Statistics.mem_mondrianConformalSetReal_iff`,
  `Statistics.mondrianConformalSet_eq_real_of_finite`:
  group-indexed Mondrian conformal quantiles and prediction sets.
- `Statistics.split_conformal_predictionSet_coverage_ge_of_exchangeable`: finite-sample split
  conformal prediction-set coverage guarantee under full coordinate exchangeability.
- `Statistics.mondrian_conformal_score_coverage_ge`,
  `Statistics.mondrian_conformal_score_coverage_real_ge`,
  `Statistics.mondrian_conformal_coverage_ge`,
  `Statistics.mondrian_conformal_coverage_real_ge`,
  `Statistics.mondrian_conformal_symmetric_coverage_ge`: finite-sample group-conditional Mondrian
  coverage guarantees under swap invariance or coordinate exchangeability.
- Base-case and sharpness results: `Statistics.mondrian_conformal_coverage_empty_calib`,
  `Statistics.mondrian_conformal_punit_eq_split`,
  `Statistics.exists_mondrian_nonexchangeable_undercoverage`.

## References

* Daniel Ovalle, Lorenz T. Biegler, Ignacio E. Grossmann, Carl D. Laird, Mateo Dulce Rubio,
  *Conformal Mixed-Integer Constraint Learning with Feasibility Guarantees*, arXiv:2506.03531
  (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Statistics

/-! ### Order-Invariant Finite-Subset Conformal Quantiles -/

section FinsetQuantile

variable {n : ℕ}

/-- Uniform empirical conformal quantile over a finite calibration index subset `I : Finset (Fin n)`
with weight `1 / (|I| + 1)` on each score in `I` and `1 / (|I| + 1)` at `+\infty`. -/
@[expose] noncomputable def finsetConformalQuantile (I : Finset (Fin n)) (s : Fin n → ℝ)
    (level : ℝ) : EReal :=
  weightedConformalQuantile (conformalNormWeight fun _ : Fin I.card ↦ 1)
    (conformalTestWeight fun _ : Fin I.card ↦ 1) (fun j ↦ s (I.orderIsoOfFin rfl j).val) level

/-- Definitional unfolding of `finsetConformalQuantile`. -/
lemma finsetConformalQuantile_def (I : Finset (Fin n)) (s : Fin n → ℝ) (level : ℝ) :
    finsetConformalQuantile I s level =
      weightedConformalQuantile (conformalNormWeight fun _ : Fin I.card ↦ 1)
        (conformalTestWeight fun _ : Fin I.card ↦ 1)
        (fun j ↦ s (I.orderIsoOfFin rfl j).val) level :=
  rfl

private lemma weightedConformalCdf_uniform_equiv {m k : ℕ} (e : Fin m ≃ Fin k) (r : Fin k → ℝ)
    (t : EReal) :
    weightedConformalCdf (conformalNormWeight fun _ : Fin m ↦ 1)
      (conformalTestWeight fun _ : Fin m ↦ 1) (fun j ↦ r (e j)) t =
    weightedConformalCdf (conformalNormWeight fun _ : Fin k ↦ 1)
      (conformalTestWeight fun _ : Fin k ↦ 1) r t := by
  have hm : m = k := Fintype.card_fin m ▸ Fintype.card_fin k ▸ Fintype.card_congr e
  subst hm
  have hw0 : ∀ _ : Fin m, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  induction t using EReal.rec with
  | bot => simp
  | coe x =>
    rw [weightedConformalCdf_coe (conformalNormWeight_nonneg hw0),
      weightedConformalCdf_coe (conformalNormWeight_nonneg hw0)]
    simp only [conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
  | top =>
    simp only [weightedConformalCdf_top (conformalNormWeight_nonneg hw0)
        (conformalTestWeight_nonneg hw0),
      sum_conformalNormWeight_add_test_eq_one hw0]

private lemma weightedConformalQuantile_uniform_equiv {m k : ℕ} (e : Fin m ≃ Fin k) (r : Fin k → ℝ)
    (level : ℝ) :
    weightedConformalQuantile (conformalNormWeight fun _ : Fin m ↦ 1)
      (conformalTestWeight fun _ : Fin m ↦ 1) (fun j ↦ r (e j)) level =
    weightedConformalQuantile (conformalNormWeight fun _ : Fin k ↦ 1)
      (conformalTestWeight fun _ : Fin k ↦ 1) r level := by
  simp only [weightedConformalQuantile_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, weightedConformalCdf_uniform_equiv]

/-- `finsetConformalQuantile` does not depend on the choice of enumeration `e : Fin m ≃ I`. -/
theorem finsetConformalQuantile_eq_weightedConformalQuantile_of_equiv {m : ℕ}
    (I : Finset (Fin n)) (e : Fin m ≃ I) (s : Fin n → ℝ) (level : ℝ) :
    finsetConformalQuantile I s level =
      weightedConformalQuantile (conformalNormWeight fun _ : Fin m ↦ 1)
        (conformalTestWeight fun _ : Fin m ↦ 1) (fun j ↦ s (e j).val) level := by
  let e₀ : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  let f : Fin m ≃ Fin I.card := e.trans e₀.symm
  have heq : (fun j ↦ s (e j).val) = (fun k ↦ s (e₀ k).val) ∘ f := by
    ext j
    simp [f]
  rw [finsetConformalQuantile_def, heq]
  exact (weightedConformalQuantile_uniform_equiv f (fun k ↦ s (e₀ k).val) level).symm

/-- On the empty subset `I = ∅` at any positive level,
`finsetConformalQuantile` equals `+\infty`. -/
@[simp, grind =]
theorem finsetConformalQuantile_empty (s : Fin n → ℝ) {level : ℝ} (hlevel : 0 < level) :
    finsetConformalQuantile (∅ : Finset (Fin n)) s level = ⊤ := by
  rw [finsetConformalQuantile_def]
  refine weightedConformalQuantile_eq_top_of_gt
    (conformalNormWeight_nonneg fun _ : Fin (∅ : Finset (Fin n)).card ↦ zero_le_one) ?_
  have hsum : ∑ i : Fin (∅ : Finset (Fin n)).card,
      conformalNormWeight (fun _ : Fin (∅ : Finset (Fin n)).card ↦ 1) i = 0 := by
    have : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by simp
    exact Finset.sum_of_isEmpty _
  linarith

/-- On `I = Finset.univ`, `finsetConformalQuantile` reduces to the split conformal quantile. -/
@[simp, grind =]
theorem finsetConformalQuantile_univ (s : Fin n → ℝ) (level : ℝ) :
    finsetConformalQuantile (Finset.univ : Finset (Fin n)) s level =
      weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
        (conformalTestWeight fun _ : Fin n ↦ 1) s level := by
  let e : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
    ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, fun ⟨j, _⟩ ↦ j, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact finsetConformalQuantile_eq_weightedConformalQuantile_of_equiv Finset.univ e s level

private lemma filter_orderIso_card_eq (I : Finset (Fin n)) (s : Fin n → ℝ) (x : ℝ) :
    (Finset.univ.filter fun j : Fin I.card ↦ s (I.orderIsoOfFin rfl j).val ≤ x).card =
      (I.filter fun i ↦ s i ≤ x).card := by
  let e₀ := (I.orderIsoOfFin rfl).toEquiv
  refine Finset.card_bij (fun j _ ↦ (e₀ j).val)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨(e₀ j).property, (Finset.mem_filter.mp hj).2⟩)
    (fun j₁ _ j₂ _ h ↦ e₀.injective (Subtype.ext h))
    (fun i hi ↦ ?_)
  obtain ⟨hiI, his⟩ := Finset.mem_filter.mp hi
  refine ⟨e₀.symm ⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have : (I.orderIsoOfFin rfl (e₀.symm ⟨i, hiI⟩)).val = i := by
      change (e₀ (e₀.symm ⟨i, hiI⟩)).val = i
      rw [e₀.apply_symm_apply]
    rwa [this]
  · simp [e₀]

/-- Exact empirical-count characterization of `finsetConformalQuantile I s level ≤ (x : EReal)`
for `level ≤ 1`. -/
theorem finsetConformalQuantile_le_iff (I : Finset (Fin n)) (s : Fin n → ℝ) {level : ℝ}
    (hlevel1 : level ≤ 1) (x : ℝ) :
    finsetConformalQuantile I s level ≤ (x : EReal) ↔
      ((I.card : ℝ) + 1) * level ≤ ((I.filter fun i ↦ s i ≤ x).card : ℝ) := by
  have hw0 : ∀ _ : Fin I.card, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  rw [finsetConformalQuantile_def,
    weightedConformalQuantile_le_iff (conformalNormWeight_nonneg hw0)
      (conformalTestWeight_nonneg hw0)
      (hlevel1.trans_eq (sum_conformalNormWeight_add_test_eq_one hw0).symm),
    weightedConformalCdf_coe (conformalNormWeight_nonneg hw0)]
  simp only [conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul,
    filter_orderIso_card_eq]
  have hpos : (0 : ℝ) < (I.card : ℝ) + 1 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos, mul_comm]

/-- Scaled `(1 + 1 / |I|) * level` empirical CDF characterization when `I.Nonempty`. -/
theorem finsetConformalQuantile_le_iff_div {I : Finset (Fin n)} (hI : I.Nonempty) (s : Fin n → ℝ)
    {level : ℝ} (hlevel1 : level ≤ 1) (x : ℝ) :
    finsetConformalQuantile I s level ≤ (x : EReal) ↔
      level * (1 + 1 / (I.card : ℝ)) ≤ ((I.filter fun i ↦ s i ≤ x).card : ℝ) / (I.card : ℝ) := by
  have hpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [finsetConformalQuantile_le_iff I s hlevel1 x, le_div_iff₀ hpos]
  have hid : level * (1 + 1 / (I.card : ℝ)) * (I.card : ℝ) = ((I.card : ℝ) + 1) * level := by
    field_simp [hpos.ne']
  rw [hid]

/-- Finite-subset characterization of `(y : EReal) ≤ finsetConformalQuantile I s level` for
`level > 0`. -/
theorem coe_le_finsetConformalQuantile_iff (I : Finset (Fin n)) (s : Fin n → ℝ) {level y : ℝ}
    (hlevel0 : 0 < level) :
    (y : EReal) ≤ finsetConformalQuantile I s level ↔
      ∀ J ⊆ I, ((I.card : ℝ) + 1) * level ≤ (J.card : ℝ) → ∃ i ∈ J, y ≤ s i := by
  have hw0 : ∀ _ : Fin I.card, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  rw [finsetConformalQuantile_def,
    coe_le_weightedConformalQuantile_iff (conformalNormWeight_nonneg hw0) hlevel0]
  let e₀ := (I.orderIsoOfFin rfl).toEquiv
  have hpos : (0 : ℝ) < (I.card : ℝ) + 1 := by positivity
  constructor
  · intro h J hJI hcard
    let K : Finset (Fin I.card) := Finset.univ.filter fun j ↦ (e₀ j).val ∈ J
    have hKcard : K.card = J.card := Finset.card_bij (fun j _ ↦ (e₀ j).val)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq ↦ e₀.injective (Subtype.ext heq))
      (fun i hi ↦ ⟨e₀.symm ⟨i, hJI hi⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hi⟩, by simp⟩)
    have hKsum : level ≤ ∑ j ∈ K, conformalNormWeight (fun _ : Fin I.card ↦ 1) j := by
      simp only [conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul, hKcard, mul_one_div,
        le_div_iff₀ hpos]
      linarith
    obtain ⟨j, hjK, hjy⟩ := h K hKsum
    exact ⟨(e₀ j).val, (Finset.mem_filter.mp hjK).2, hjy⟩
  · intro h K hK
    let J : Finset (Fin n) := K.image fun j ↦ (e₀ j).val
    have hJI : J ⊆ I := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact (e₀ j).property
    have hJcard : J.card = K.card := Finset.card_image_of_injective K
      (fun j₁ j₂ heq ↦ e₀.injective (Subtype.ext heq))
    have hJbound : ((I.card : ℝ) + 1) * level ≤ (J.card : ℝ) := by
      simp only [conformalNormWeight_const_one, Finset.sum_const, nsmul_eq_mul, mul_one_div,
        le_div_iff₀ hpos] at hK
      rw [hJcard]
      linarith
    obtain ⟨i, hiJ, hyi⟩ := h J hJI hJbound
    rcases Finset.mem_image.mp hiJ with ⟨j, hjK, rfl⟩
    exact ⟨j, hjK, hyi⟩

/-- Nonnegativity of `(finsetConformalQuantile I s level).toReal` for nonnegative scores on `I`. -/
theorem finsetConformalQuantile_toReal_nonneg (I : Finset (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i ∈ I, 0 ≤ s i) (level : ℝ) :
    0 ≤ (finsetConformalQuantile I s level).toReal := by
  have hw0 : ∀ _ : Fin I.card, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  rw [finsetConformalQuantile_def]
  exact weightedConformalQuantileReal_nonneg (conformalNormWeight_nonneg hw0)
    (conformalTestWeight fun _ : Fin I.card ↦ 1)
    (fun j ↦ hs _ (I.orderIsoOfFin rfl j).property) level

end FinsetQuantile

/-! ### Mondrian Group Conformal Quantiles and Prediction Sets -/

section MondrianDefs

variable {X Y K : Type*} [DecidableEq K] {n : ℕ}

/-- Calibration indices `i : Fin n` belonging to the same Mondrian group `g (X_i, Y_i) = g (x, y)`
as the candidate pair `(x, y)`. -/
@[expose] def mondrianGroupIndices (g : X → Y → K) (XCalib : Fin n → X) (YCalib : Fin n → Y)
    (x : X) (y : Y) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ g (XCalib i) (YCalib i) = g x y

/-- Definitional unfolding of `mondrianGroupIndices`. -/
lemma mondrianGroupIndices_def (g : X → Y → K) (XCalib : Fin n → X) (YCalib : Fin n → Y)
    (x : X) (y : Y) :
    mondrianGroupIndices g XCalib YCalib x y =
      Finset.univ.filter fun i ↦ g (XCalib i) (YCalib i) = g x y :=
  rfl

/-- Membership characterization for `mondrianGroupIndices`. -/
@[simp, grind =]
lemma mem_mondrianGroupIndices_iff {g : X → Y → K} {XCalib : Fin n → X} {YCalib : Fin n → Y}
    {x : X} {y : Y} {i : Fin n} :
    i ∈ mondrianGroupIndices g XCalib YCalib x y ↔ g (XCalib i) (YCalib i) = g x y := by
  simp [mondrianGroupIndices_def]

/-- Extended-real group-conditional Mondrian conformal quantile for candidate `(x, y)` at level
`level` (typically `1 - α`). -/
@[expose] noncomputable def mondrianConformalQuantile (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (x : X) (y : Y) (level : ℝ) : EReal :=
  finsetConformalQuantile (mondrianGroupIndices g XCalib YCalib x y)
    (fun i ↦ score (XCalib i) (YCalib i)) level

/-- Definitional unfolding of `mondrianConformalQuantile`. -/
lemma mondrianConformalQuantile_def (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (x : X) (y : Y) (level : ℝ) :
    mondrianConformalQuantile score g XCalib YCalib x y level =
      finsetConformalQuantile (mondrianGroupIndices g XCalib YCalib x y)
        (fun i ↦ score (XCalib i) (YCalib i)) level :=
  rfl

/-- Real-valued projection of `mondrianConformalQuantile`. -/
@[expose] noncomputable def mondrianConformalQuantileReal (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (x : X) (y : Y) (level : ℝ) : ℝ :=
  (mondrianConformalQuantile score g XCalib YCalib x y level).toReal

/-- Definitional unfolding of `mondrianConformalQuantileReal`. -/
lemma mondrianConformalQuantileReal_def (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (x : X) (y : Y) (level : ℝ) :
    mondrianConformalQuantileReal score g XCalib YCalib x y level =
      (mondrianConformalQuantile score g XCalib YCalib x y level).toReal :=
  rfl

/-- Mondrian conformal prediction set
`{y ∈ Yset | (score x y : EReal) ≤ mondrianConformalQuantile score g XCalib YCalib x y (1 - α)}`.
-/
@[expose] def mondrianConformalSet (Yset : Set Y) (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) : Set Y :=
  {y ∈ Yset | (score x y : EReal) ≤ mondrianConformalQuantile score g XCalib YCalib x y (1 - α)}

/-- Definitional unfolding of `mondrianConformalSet`. -/
lemma mondrianConformalSet_def (Yset : Set Y) (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) :
    mondrianConformalSet Yset score g XCalib YCalib α x =
      {y ∈ Yset | (score x y : EReal) ≤
        mondrianConformalQuantile score g XCalib YCalib x y (1 - α)} :=
  rfl

/-- Membership characterization for `mondrianConformalSet`. -/
@[simp, grind =]
lemma mem_mondrianConformalSet_iff {Yset : Set Y} {score : X → Y → ℝ} {g : X → Y → K}
    {XCalib : Fin n → X} {YCalib : Fin n → Y} {α : ℝ} {x : X} {y : Y} :
    y ∈ mondrianConformalSet Yset score g XCalib YCalib α x ↔
      y ∈ Yset ∧ (score x y : EReal) ≤
        mondrianConformalQuantile score g XCalib YCalib x y (1 - α) :=
  Iff.rfl

/-- Real-threshold Mondrian conformal prediction set using `mondrianConformalQuantileReal`. -/
@[expose] def mondrianConformalSetReal (Yset : Set Y) (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) : Set Y :=
  {y ∈ Yset | score x y ≤ mondrianConformalQuantileReal score g XCalib YCalib x y (1 - α)}

/-- Definitional unfolding of `mondrianConformalSetReal`. -/
lemma mondrianConformalSetReal_def (Yset : Set Y) (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) :
    mondrianConformalSetReal Yset score g XCalib YCalib α x =
      {y ∈ Yset | score x y ≤
        mondrianConformalQuantileReal score g XCalib YCalib x y (1 - α)} :=
  rfl

/-- Membership characterization for `mondrianConformalSetReal`. -/
@[simp, grind =]
lemma mem_mondrianConformalSetReal_iff {Yset : Set Y} {score : X → Y → ℝ} {g : X → Y → K}
    {XCalib : Fin n → X} {YCalib : Fin n → Y} {α : ℝ} {x : X} {y : Y} :
    y ∈ mondrianConformalSetReal Yset score g XCalib YCalib α x ↔
      y ∈ Yset ∧ score x y ≤ mondrianConformalQuantileReal score g XCalib YCalib x y (1 - α) :=
  Iff.rfl

/-- When the group quantile is finite (`< ⊤` and `≠ ⊥`), `mondrianConformalSet` coincides with
`mondrianConformalSetReal`. -/
theorem mondrianConformalSet_eq_real_of_finite (Yset : Set Y) (score : X → Y → ℝ) (g : X → Y → K)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (x : X) (hfin : ∀ y ∈ Yset, 1 - α ≤
      ((mondrianGroupIndices g XCalib YCalib x y).card : ℝ) /
        (((mondrianGroupIndices g XCalib YCalib x y).card : ℝ) + 1)) :
    mondrianConformalSet Yset score g XCalib YCalib α x =
      mondrianConformalSetReal Yset score g XCalib YCalib α x := by
  ext y
  simp only [mem_mondrianConformalSet_iff, mem_mondrianConformalSetReal_iff]
  refine and_congr_right fun hy ↦ ?_
  have hlevel0 : 0 < 1 - α := sub_pos.mpr hα.2
  let I := mondrianGroupIndices g XCalib YCalib x y
  have hsum_eq : ∑ j : Fin I.card, conformalNormWeight (fun _ : Fin I.card ↦ 1) j =
      (I.card : ℝ) / ((I.card : ℝ) + 1) := by
    simp only [conformalNormWeight_const_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hsum_le : 1 - α ≤ ∑ j : Fin I.card, conformalNormWeight (fun _ : Fin I.card ↦ 1) j :=
    (hfin y hy).trans_eq hsum_eq.symm
  have hcoe : (mondrianConformalQuantileReal score g XCalib YCalib x y (1 - α) : EReal) =
      mondrianConformalQuantile score g XCalib YCalib x y (1 - α) := by
    rw [mondrianConformalQuantileReal_def, mondrianConformalQuantile_def,
      finsetConformalQuantile_def]
    exact coe_weightedConformalQuantileReal
      (conformalNormWeight_nonneg fun _ : Fin I.card ↦ zero_le_one)
      (conformalTestWeight fun _ : Fin I.card ↦ 1) _ hlevel0 hsum_le
  rw [← hcoe, EReal.coe_le_coe_iff]

end MondrianDefs

/-! ### Split Conformal Bridge from Full Exchangeability -/

section SplitBridge

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

private lemma swappedJointScoreLaw_eq_of_exchangeable (P : Measure Ω)
    {XObs : Fin (n + 1) → Ω → X} {YObs : Fin (n + 1) → Ω → Y}
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    {score : X → Y → ℝ} (hscore : Measurable (Function.uncurry score)) (i : Fin n) :
    swappedJointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)) i =
      jointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)) := by
  let σ := Equiv.swap i.castSucc (Fin.last n)
  let Z : Ω → Fin (n + 1) → X × Y := fun ω j ↦ (XObs j ω, YObs j ω)
  let Φ : (Fin (n + 1) → X × Y) → (Fin (n + 1) → ℝ) := fun z j ↦ score (z j).1 (z j).2
  have hZ : Measurable Z := Measurable.of_eval hXY
  have hΦ : Measurable Φ := Measurable.of_eval fun j ↦ hscore.comp (measurable_pi_apply j)
  have hL : (fun ω j ↦ score (XObs (σ j) ω) (YObs (σ j) ω)) = Φ ∘ (fun ω j ↦ Z ω (σ j)) := rfl
  have hR : (fun ω j ↦ score (XObs j ω) (YObs j ω)) = Φ ∘ Z := rfl
  rw [swappedJointScoreLaw_def, jointScoreLaw_def, hL, hR,
    ← Measure.map_map hΦ (measurable_comp_perm hZ σ),
    ← Measure.map_map hΦ hZ, hexch σ]

/-- **Split conformal prediction-set coverage from coordinate exchangeability** (Angelopoulos,
Barber, and Bates, Theorem 3.2): if `(X_0, Y_0), ..., (X_n, Y_n)` are exchangeable and `Y_n ∈ Yset`
almost surely, then the uniform split conformal prediction set covers `Y_n` with probability at
least `1 - α`. -/
theorem split_conformal_predictionSet_coverage_ge_of_exchangeable (P : Measure Ω)
    [IsProbabilityMeasure P] (Yset : Set Y) {score : X → Y → ℝ}
    (hscore : Measurable (Function.uncurry score))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ conformalPredictionSet Yset score
      (weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
        (conformalTestWeight fun _ : Fin n ↦ 1)
        (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - α))
      (XObs (Fin.last n) ω)} := by
  have hw0 : ∀ _ : Fin n, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hS : ∀ j, Measurable (fun ω ↦ score (XObs j ω) (YObs j ω)) :=
    fun j ↦ hscore.comp (hXY j)
  have hcov := weighted_conformal_predictionSet_coverage_ge P Yset score XObs YObs hα
    (conformalNormWeight_nonneg hw0) (conformalNormWeight_le_conformalTestWeight hw0 fun _ ↦ le_rfl)
    (sum_conformalNormWeight_add_test_eq_one hw0) hS hY
  have hzero : ∑ i : Fin n, conformalNormWeight (fun _ : Fin n ↦ 1) i *
      ProbabilityTheory.probTvDist
        (swappedJointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω)) i)
        (jointScoreLaw P (fun j ω ↦ score (XObs j ω) (YObs j ω))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [swappedJointScoreLaw_eq_of_exchangeable P hexch hXY hscore i,
        ProbabilityTheory.probTvDist_self, mul_zero]
  rwa [hzero, sub_zero] at hcov

end SplitBridge

/-! ### Mondrian Group-Conditional Coverage Theorems -/

section MondrianCoverage

section SliceHelpers

variable {Ω K : Type*} {n : ℕ}

private def mondrianSliceEvent (G : Fin (n + 1) → Ω → K) (k : K) (I : Finset (Fin n)) :
    Set Ω :=
  {ω | (∀ i ∈ I, G i.castSucc ω = k) ∧ (∀ i ∉ I, G i.castSucc ω ≠ k) ∧ G (Fin.last n) ω = k}

private lemma measurableSet_mondrianSliceEvent [MeasurableSpace Ω] [MeasurableSpace K]
    [MeasurableSingletonClass K] {G : Fin (n + 1) → Ω → K} (hG : ∀ j, Measurable (G j))
    (k : K) (I : Finset (Fin n)) :
    MeasurableSet (mondrianSliceEvent G k I) := by
  have heq : mondrianSliceEvent G k I =
      (⋂ i ∈ I, (G i.castSucc) ⁻¹' {k}) ∩
        (⋂ i ∈ Iᶜ, ((G i.castSucc) ⁻¹' {k})ᶜ) ∩ (G (Fin.last n) ⁻¹' {k}) := by
    ext ω
    simp [mondrianSliceEvent, and_assoc]
  rw [heq]
  refine ((MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun _ ↦
      (hG i.castSucc) (measurableSet_singleton k)).inter
    (MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun _ ↦
      ((hG i.castSucc) (measurableSet_singleton k)).compl)).inter
    ((hG (Fin.last n)) (measurableSet_singleton k))

private lemma pairwiseDisjoint_mondrianSliceEvent (G : Fin (n + 1) → Ω → K) (k : K) :
    ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (mondrianSliceEvent G k) := by
  intro I₁ _ I₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  apply hne
  ext i
  exact ⟨fun hi ↦ by_contra fun hi2 ↦ h₂.2.1 i hi2 (h₁.1 i hi),
    fun hi ↦ by_contra fun hi1 ↦ h₁.2.1 i hi1 (h₂.1 i hi)⟩

private lemma biUnion_mondrianSliceEvent (G : Fin (n + 1) → Ω → K) (k : K) :
    (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), mondrianSliceEvent G k I) =
      {ω | G (Fin.last n) ω = k} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I, hI⟩
    exact hI.2.2
  · intro hk
    refine ⟨Finset.univ.filter fun i ↦ G i.castSucc ω = k, ?_⟩
    simp [mondrianSliceEvent, hk]

private lemma mem_mondrianSliceEvent_filter_eq [DecidableEq K] {G : Fin (n + 1) → Ω → K} {k : K}
    {I : Finset (Fin n)} {ω : Ω} (hω : ω ∈ mondrianSliceEvent G k I) :
    (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω) = I := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hω.2.2]
  exact ⟨fun h ↦ by_contra fun hi ↦ hω.2.1 i hi h, fun hi ↦ hω.1 i hi⟩

private lemma slice_cond_coverage_ge [MeasurableSpace Ω] [MeasurableSpace K]
    [MeasurableSingletonClass K] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {G : Fin (n + 1) → Ω → K}
    (hS : ∀ j, Measurable (S j)) (hG : ∀ j, Measurable (G j))
    (hexch : ∀ i : Fin n,
      P.map (fun ω j ↦ (S (Equiv.swap i.castSucc (Fin.last n) j) ω,
          G (Equiv.swap i.castSucc (Fin.last n) j) ω)) =
        P.map (fun ω j ↦ (S j ω, G j ω)))
    (k : K) (I : Finset (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) * P (mondrianSliceEvent G k I) ≤
      P (mondrianSliceEvent G k I ∩
        {ω | (S (Fin.last n) ω : EReal) ≤
          finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := by
  by_cases hEI0 : P (mondrianSliceEvent G k I) = 0
  · simp [hEI0]
  have hEI_meas := measurableSet_mondrianSliceEvent hG k I
  let Q : Measure Ω := P[|mondrianSliceEvent G k I]
  have hQ_prob : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEI0
  let e₀ : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  let S_I : Fin (I.card + 1) → Ω → ℝ := fun j ω ↦
    Fin.lastCases (S (Fin.last n) ω) (fun m ↦ S (e₀ m).val.castSucc ω) j
  have hS_I_meas : ∀ j, Measurable (S_I j) := fun j ↦ by
    induction j using Fin.lastCases with
    | last => simpa [S_I] using hS (Fin.last n)
    | cast m => simpa [S_I] using hS (e₀ m).val.castSucc
  have hexch_I : ∀ m : Fin I.card,
      swappedJointScoreLaw Q S_I m = jointScoreLaw Q S_I := fun m ↦ by
    let i₀ : Fin n := (e₀ m).val
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
    let τ : Equiv.Perm (Fin (I.card + 1)) := Equiv.swap m.castSucc (Fin.last I.card)
    let embed : Fin (I.card + 1) → Fin (n + 1) :=
      Fin.lastCases (Fin.last n) (fun q ↦ (e₀ q).val.castSucc)
    have h_embed_swap : ∀ j : Fin (I.card + 1), σ (embed j) = embed (τ j) := fun j ↦ by
      refine Fin.lastCases ?_ (fun q ↦ ?_) j
      · simp [embed, σ, τ, i₀]
      · by_cases hqm : q = m
        · subst hqm
          simp [embed, σ, τ, i₀]
        · have hne_i : (e₀ q).val.castSucc ≠ i₀.castSucc := by
            intro h
            exact hqm (e₀.injective (Subtype.ext (Fin.castSucc_inj.mp h)))
          have hne_last : (e₀ q).val.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
          have hqm_cs : q.castSucc ≠ m.castSucc := Fin.castSucc_inj.ne.mpr hqm
          have hq_last : q.castSucc ≠ Fin.last I.card := Fin.castSucc_ne_last _
          simp [embed, σ, τ, Equiv.swap_apply_of_ne_of_ne hne_i hne_last,
            Equiv.swap_apply_of_ne_of_ne hqm_cs hq_last]
    have hS_I_eq : ∀ ω j, S_I j ω = S (embed j) ω := fun ω j ↦ by
      induction j using Fin.lastCases <;> simp [S_I, embed]
    have hS_I_swap : ∀ ω j, S_I (τ j) ω = S (σ (embed j)) ω := fun ω j ↦ by
      rw [hS_I_eq, h_embed_swap]
    let slicePred : (Fin (n + 1) → ℝ × K) → Prop := fun z ↦
      (∀ i ∈ I, (z i.castSucc).2 = k) ∧ (∀ i ∉ I, (z i.castSucc).2 ≠ k) ∧
        (z (Fin.last n)).2 = k
    have hSlice_perm : ∀ z : Fin (n + 1) → ℝ × K,
        slicePred (fun j ↦ z (σ j)) ↔ slicePred z := fun z ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
        · by_cases hi0 : i = i₀
          · subst hi0; simpa [σ] using h.2.2
          · have hne : i.castSucc ≠ i₀.castSucc := Fin.castSucc_inj.ne.mpr hi0
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last i)] using h.1 i hi
        · have hne : i.castSucc ≠ i₀.castSucc :=
            Fin.castSucc_inj.ne.mpr (fun heq ↦ hi (heq ▸ (e₀ m).property))
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last i)] using h.2.1 i hi
        · simpa [σ] using h.1 i₀ (e₀ m).property
      · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
        · by_cases hi0 : i = i₀
          · subst hi0; simpa [σ] using h.2.2
          · have hne : i.castSucc ≠ i₀.castSucc := Fin.castSucc_inj.ne.mpr hi0
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last i)] using h.1 i hi
        · have hne : i.castSucc ≠ i₀.castSucc :=
            Fin.castSucc_inj.ne.mpr (fun heq ↦ hi (heq ▸ (e₀ m).property))
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last i)] using h.2.1 i hi
        · simpa [σ] using h.1 i₀ (e₀ m).property
    ext A hA
    rw [swappedJointScoreLaw_def, jointScoreLaw_def,
      Measure.map_apply (Measurable.of_eval fun j ↦ hS_I_meas (τ j)) hA,
      Measure.map_apply (Measurable.of_eval hS_I_meas) hA]
    simp only [Q, cond_apply hEI_meas]
    congr 1
    let Z : Ω → Fin (n + 1) → ℝ × K := fun ω j ↦ (S j ω, G j ω)
    let Zσ : Ω → Fin (n + 1) → ℝ × K := fun ω j ↦ Z ω (σ j)
    let E_set : Set (Fin (n + 1) → ℝ × K) :=
      {z | slicePred z ∧ (fun j ↦ (z (embed j)).1) ∈ A}
    have hE_set : MeasurableSet E_set := by
      have hslice_meas : MeasurableSet {z : Fin (n + 1) → ℝ × K | slicePred z} := by
        have h1 : {z : Fin (n + 1) → ℝ × K | slicePred z} =
            (⋂ i ∈ I, (fun z : Fin (n + 1) → ℝ × K ↦ (z i.castSucc).2) ⁻¹' {k}) ∩
            (⋂ i ∈ Iᶜ, ((fun z : Fin (n + 1) → ℝ × K ↦ (z i.castSucc).2) ⁻¹' {k})ᶜ) ∩
            ((fun z : Fin (n + 1) → ℝ × K ↦ (z (Fin.last n)).2) ⁻¹' {k}) := by
          ext z; simp [slicePred, and_assoc]
        rw [h1]
        refine ((MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun _ ↦
            (measurable_snd.comp (measurable_pi_apply i.castSucc))
              (measurableSet_singleton k)).inter
          (MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun _ ↦
            ((measurable_snd.comp (measurable_pi_apply i.castSucc))
              (measurableSet_singleton k)).compl)).inter
          ((measurable_snd.comp (measurable_pi_apply (Fin.last n))) (measurableSet_singleton k))
      have hproj_meas : Measurable (fun z : Fin (n + 1) → ℝ × K ↦ fun j ↦ (z (embed j)).1) :=
        Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply (embed j))
      exact hslice_meas.inter (hA.preimage hproj_meas)
    have hZ_meas : Measurable Z := Measurable.of_eval fun j ↦ (hS j).prodMk (hG j)
    have hZσ_meas : Measurable Zσ := Measurable.of_eval fun j ↦ (hS (σ j)).prodMk (hG (σ j))
    have hL_eq : mondrianSliceEvent G k I ∩ (fun ω j ↦ S_I (τ j) ω) ⁻¹' A = Zσ ⁻¹' E_set := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, E_set, Set.mem_ofPred_eq]
      rw [hSlice_perm (Z ω)]
      refine and_congr Iff.rfl ?_
      simp [Zσ, Z, hS_I_swap]
    have hR_eq : mondrianSliceEvent G k I ∩ (fun ω j ↦ S_I j ω) ⁻¹' A = Z ⁻¹' E_set := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, E_set, Set.mem_ofPred_eq]
      refine and_congr Iff.rfl ?_
      simp [Z, hS_I_eq]
    rw [hL_eq, hR_eq, ← Measure.map_apply hZσ_meas hE_set, ← Measure.map_apply hZ_meas hE_set]
    have hmap : Measure.map Zσ P = Measure.map Z P := by simpa [Zσ, Z, σ] using hexch i₀
    exact congrArg (fun μ : Measure (Fin (n + 1) → ℝ × K) ↦ μ E_set) hmap
  have hcov := split_conformal_coverage_ge Q hα hS_I_meas hexch_I
  have hcov_set : {ω | (S_I (Fin.last I.card) ω : EReal) ≤
        weightedConformalQuantile (conformalNormWeight fun _ : Fin I.card ↦ 1)
          (conformalTestWeight fun _ : Fin I.card ↦ 1)
          (fun m ↦ S_I m.castSucc ω) (1 - α)} =
      {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S_I, Fin.lastCases_last, Fin.lastCases_castSucc,
      finsetConformalQuantile_def]
    rfl
  rw [hcov_set] at hcov
  have hQ_enn : ENNReal.ofReal (1 - α) ≤
      Q {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _), ← Measure.real_def]
    exact ENNReal.ofReal_le_ofReal hcov
  rw [show Q = P[|mondrianSliceEvent G k I] from rfl, cond_apply hEI_meas] at hQ_enn
  calc ENNReal.ofReal (1 - α) * P (mondrianSliceEvent G k I)
      ≤ ((P (mondrianSliceEvent G k I))⁻¹ *
          P (mondrianSliceEvent G k I ∩ {ω | (S (Fin.last n) ω : EReal) ≤
            finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)})) *
          P (mondrianSliceEvent G k I) := by gcongr
    _ = P (mondrianSliceEvent G k I ∩ {ω | (S (Fin.last n) ω : EReal) ≤
            finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := by
      rw [mul_assoc, mul_comm (P _), ← mul_assoc,
        ENNReal.inv_mul_cancel hEI0 (measure_ne_top P _), one_mul]

end SliceHelpers

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K]
  [DecidableEq K] {n : ℕ}

/-- **Mondrian conformal coverage guarantee (score-group form)**: given measurable scores
`S_0, ..., S_n` and group labels `G_0, ..., G_n` whose joint law is invariant under calibration-test
coordinate swaps, for every group `k` with `P {G_n = k} ≠ 0`, conditional on `G_n = k`, the
test score `S_n` is bounded by the group-`k` conformal quantile with conditional probability at
least `1 - α`. -/
theorem mondrian_conformal_score_coverage_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {G : Fin (n + 1) → Ω → K}
    (hS : ∀ j, Measurable (S j)) (hG : ∀ j, Measurable (G j))
    (hexch : ∀ i : Fin n,
      P.map (fun ω j ↦ (S (Equiv.swap i.castSucc (Fin.last n) j) ω,
          G (Equiv.swap i.castSucc (Fin.last n) j) ω)) =
        P.map (fun ω j ↦ (S j ω, G j ω)))
    {k : K} (hk : P {ω | G (Fin.last n) ω = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      P[{ω | (S (Fin.last n) ω : EReal) ≤
          finsetConformalQuantile
            (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
            (fun i ↦ S i.castSucc ω) (1 - α)} |
        {ω | G (Fin.last n) ω = k}] := by
  let B : Set Ω := {ω | G (Fin.last n) ω = k}
  let C : Set Ω := {ω | (S (Fin.last n) ω : EReal) ≤
    finsetConformalQuantile
      (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
      (fun i ↦ S i.castSucc ω) (1 - α)}
  have hB : MeasurableSet B := (hG (Fin.last n)) (measurableSet_singleton k)
  have hB_eq : B = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), mondrianSliceEvent G k I :=
    (biUnion_mondrianSliceEvent G k).symm
  have hP_B : P B = ∑ I : Finset (Fin n), P (mondrianSliceEvent G k I) := by
    rw [hB_eq, measure_biUnion_finset (pairwiseDisjoint_mondrianSliceEvent G k)
      fun I _ ↦ measurableSet_mondrianSliceEvent hG k I]
  have hBC_eq : B ∩ C = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      (mondrianSliceEvent G k I ∩
        {ω | (S (Fin.last n) ω : EReal) ≤
          finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := by
    ext ω
    simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left]
    constructor
    · rintro ⟨hkω, hle⟩
      have hω : ω ∈ mondrianSliceEvent G k
          (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = k) :=
        ⟨fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun _ hi ↦ by simpa using hi, hkω⟩
      refine ⟨_, hω, ?_⟩
      simpa [hkω] using hle
    · rintro ⟨I, hω, hle⟩
      refine ⟨hω.2.2, ?_⟩
      rwa [mem_mondrianSliceEvent_filter_eq hω]
  have hDisjC : ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun I ↦ mondrianSliceEvent G k I ∩
        {ω | (S (Fin.last n) ω : EReal) ≤
          finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := by
    intro I₁ _ I₂ _ hne
    exact ((pairwiseDisjoint_mondrianSliceEvent G k)
      (Finset.mem_coe.mpr (Finset.mem_univ I₁))
      (Finset.mem_coe.mpr (Finset.mem_univ I₂)) hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hMeasC : ∀ I : Finset (Fin n), MeasurableSet (mondrianSliceEvent G k I ∩
      {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile I (fun i ↦ S i.castSucc ω) (1 - α)}) := fun I ↦ by
    refine (measurableSet_mondrianSliceEvent hG k I).inter ?_
    have hw0 : ∀ _ : Fin I.card, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    simpa only [finsetConformalQuantile_def] using measurableSet_le_weightedConformalQuantile
      (conformalNormWeight_nonneg hw0) (sub_pos.mpr hα.2)
      (fun j ↦ hS (I.orderIsoOfFin rfl j).val.castSucc) (hS (Fin.last n))
  have hP_BC : ENNReal.ofReal (1 - α) * P B ≤ P (B ∩ C) := by
    rw [hBC_eq, measure_biUnion_finset hDisjC fun I _ ↦ hMeasC I, hP_B, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ ↦ slice_cond_coverage_ge P hS hG hexch k I hα
  rw [cond_apply hB]
  calc ENNReal.ofReal (1 - α)
      = (P B)⁻¹ * (ENNReal.ofReal (1 - α) * P B) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hk (measure_ne_top P B), mul_one]
    _ ≤ (P B)⁻¹ * P (B ∩ C) := by gcongr

/-- Real-valued form of `mondrian_conformal_score_coverage_ge`. -/
theorem mondrian_conformal_score_coverage_real_ge (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {G : Fin (n + 1) → Ω → K}
    (hS : ∀ j, Measurable (S j)) (hG : ∀ j, Measurable (G j))
    (hexch : ∀ i : Fin n,
      P.map (fun ω j ↦ (S (Equiv.swap i.castSucc (Fin.last n) j) ω,
          G (Equiv.swap i.castSucc (Fin.last n) j) ω)) =
        P.map (fun ω j ↦ (S j ω, G j ω)))
    {k : K} (hk : P {ω | G (Fin.last n) ω = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤
      (P[|{ω | G (Fin.last n) ω = k}]).real {ω | (S (Fin.last n) ω : EReal) ≤
        finsetConformalQuantile
          (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
          (fun i ↦ S i.castSucc ω) (1 - α)} := by
  have hQ : IsProbabilityMeasure (P[|{ω | G (Fin.last n) ω = k}]) := cond_isProbabilityMeasure hk
  have henn := mondrian_conformal_score_coverage_ge P hS hG hexch hk hα
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_ofReal (sub_pos.mpr hα.2).le] at hreal

/-- **Mondrian conformal prediction coverage guarantee** (Vovk et al., 2003; Angelopoulos, Barber,
and Bates, Theorem 4.11): for exchangeable data `(X_0, Y_0), ..., (X_n, Y_n)` with `Y_n ∈ Yset`
almost surely and any group `k` of positive test probability, the Mondrian conformal prediction
set achieves conditional coverage at least `1 - α` given `g(X_n, Y_n) = k`. -/
theorem mondrian_conformal_coverage_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y) {score : X → Y → ℝ} {g : X → Y → K}
    (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset)
    {k : K} (hk : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      P[{ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} |
        {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}] := by
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (XObs j ω) (YObs j ω)
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hS : ∀ j, Measurable (S j) := fun j ↦ hscore.comp (hXY j)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  have hexch_SG : ∀ i : Fin n,
      P.map (fun ω j ↦ (S (Equiv.swap i.castSucc (Fin.last n) j) ω,
          G (Equiv.swap i.castSucc (Fin.last n) j) ω)) =
        P.map (fun ω j ↦ (S j ω, G j ω)) := fun i ↦ by
    let σ := Equiv.swap i.castSucc (Fin.last n)
    let Z : Ω → Fin (n + 1) → X × Y := fun ω j ↦ (XObs j ω, YObs j ω)
    let Φ : (Fin (n + 1) → X × Y) → (Fin (n + 1) → ℝ × K) :=
      fun z j ↦ (score (z j).1 (z j).2, g (z j).1 (z j).2)
    have hZ : Measurable Z := Measurable.of_eval hXY
    have hΦ : Measurable Φ := Measurable.of_eval fun j ↦
      (hscore.comp (measurable_pi_apply j)).prodMk (hg.comp (measurable_pi_apply j))
    rw [show (fun ω j ↦ (S (σ j) ω, G (σ j) ω)) = Φ ∘ (fun ω j ↦ Z ω (σ j)) from rfl,
      show (fun ω j ↦ (S j ω, G j ω)) = Φ ∘ Z from rfl,
      ← Measure.map_map hΦ (measurable_comp_perm hZ σ), ← Measure.map_map hΦ hZ, hexch σ]
  have hcov := mondrian_conformal_score_coverage_ge P hS hG hexch_SG hk hα
  let B : Set Ω := {ω | G (Fin.last n) ω = k}
  let A : Set Ω := {ω | (S (Fin.last n) ω : EReal) ≤
    finsetConformalQuantile
      (Finset.univ.filter fun i : Fin n ↦ G i.castSucc ω = G (Fin.last n) ω)
      (fun i ↦ S i.castSucc ω) (1 - α)}
  let C : Set Ω := {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
    (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)}
  have hB : MeasurableSet B := (hG (Fin.last n)) (measurableSet_singleton k)
  have hsub : B ∩ A ⊆ (B ∩ C) ∪ {ω | YObs (Fin.last n) ω ∉ Yset} := fun ω ⟨hωB, hωA⟩ ↦ by
    by_cases hy : YObs (Fin.last n) ω ∈ Yset
    · exact Or.inl ⟨hωB, hy, hωA⟩
    · exact Or.inr hy
  have hle : P (B ∩ A) ≤ P (B ∩ C) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp hY, add_zero]))
  refine hcov.trans ?_
  rw [cond_apply hB, cond_apply hB]
  gcongr

/-- Real-valued prediction-set form of `mondrian_conformal_coverage_ge`. -/
theorem mondrian_conformal_coverage_real_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y) {score : X → Y → ℝ} {g : X → Y → K}
    (hscore : Measurable (Function.uncurry score)) (hg : Measurable (Function.uncurry g))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last n) ω ∈ Yset)
    {k : K} (hk : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤
      (P[|{ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}]).real
        {ω | YObs (Fin.last n) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last n) ω)} := by
  have hQ : IsProbabilityMeasure (P[|{ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}]) :=
    cond_isProbabilityMeasure hk
  have henn := mondrian_conformal_coverage_ge P Yset hscore hg XObs YObs hXY hexch hY hk hα
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_ofReal (sub_pos.mpr hα.2).le] at hreal

/-- **Mondrian conformal coverage for general symmetric (data-dependent) score functions**: if
`scoreFun : (Fin (n + 1) → X × Y) → Fin (n + 1) → ℝ` is measurable and permutation-equivariant
(`scoreFun (z ∘ σ) j = scoreFun z (σ j)`), then conditional on `g(X_n, Y_n) = k`, the test score
`scoreFun Z (Fin.last n)` lies below the group-`k` calibration quantile with conditional probability
at least `1 - α`. -/
theorem mondrian_conformal_symmetric_coverage_ge {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {scoreFun : (Fin (n + 1) → X × Y) → Fin (n + 1) → ℝ} {g : X → Y → K}
    (hscore : Measurable scoreFun)
    (hsym : ∀ (z : Fin (n + 1) → X × Y) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)),
      scoreFun (fun q ↦ z (σ q)) j = scoreFun z (σ j))
    (hg : Measurable (Function.uncurry g))
    (XObs : Fin (n + 1) → Ω → X) (YObs : Fin (n + 1) → Ω → Y)
    (hXY : ∀ j, Measurable (fun ω ↦ (XObs j ω, YObs j ω)))
    (hexch : ProbabilityTheory.IsExchangeable (fun ω j ↦ (XObs j ω, YObs j ω)) P)
    {k : K} (hk : P {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k} ≠ 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - α) ≤
      P[{ω | (scoreFun (fun q ↦ (XObs q ω, YObs q ω)) (Fin.last n) : EReal) ≤
          finsetConformalQuantile
            (Finset.univ.filter fun i : Fin n ↦
              g (XObs i.castSucc ω) (YObs i.castSucc ω) =
                g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω))
            (fun i ↦ scoreFun (fun q ↦ (XObs q ω, YObs q ω)) i.castSucc) (1 - α)} |
        {ω | g (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) = k}] := by
  let Z : Ω → Fin (n + 1) → X × Y := fun ω q ↦ (XObs q ω, YObs q ω)
  let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ scoreFun (Z ω) j
  let G : Fin (n + 1) → Ω → K := fun j ω ↦ g (XObs j ω) (YObs j ω)
  have hZ : Measurable Z := Measurable.of_eval hXY
  have hS : ∀ j, Measurable (S j) := fun j ↦ (measurable_pi_apply j).comp (hscore.comp hZ)
  have hG : ∀ j, Measurable (G j) := fun j ↦ hg.comp (hXY j)
  have hexch_SG : ∀ i : Fin n,
      P.map (fun ω j ↦ (S (Equiv.swap i.castSucc (Fin.last n) j) ω,
          G (Equiv.swap i.castSucc (Fin.last n) j) ω)) =
        P.map (fun ω j ↦ (S j ω, G j ω)) := fun i ↦ by
    let σ := Equiv.swap i.castSucc (Fin.last n)
    let Φ : (Fin (n + 1) → X × Y) → (Fin (n + 1) → ℝ × K) :=
      fun z j ↦ (scoreFun z j, g (z j).1 (z j).2)
    have hΦ : Measurable Φ := Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp hscore).prodMk (hg.comp (measurable_pi_apply j))
    have hL : (fun ω j ↦ (S (σ j) ω, G (σ j) ω)) = Φ ∘ (fun ω q ↦ Z ω (σ q)) := by
      ext ω j <;> [exact (hsym (Z ω) σ j).symm; rfl]
    have hR : (fun ω j ↦ (S j ω, G j ω)) = Φ ∘ Z := rfl
    rw [hL, hR, ← Measure.map_map hΦ (measurable_comp_perm hZ σ), ← Measure.map_map hΦ hZ, hexch σ]
  exact mondrian_conformal_score_coverage_ge P hS hG hexch_SG hk hα

end MondrianCoverage

/-! ### Base Cases and Sharpness Witnesses -/

section BaseAndSharpness

/-- Empty-calibration base case (`n = 0`): the Mondrian conformal prediction set covers `Yset`
with conditional probability `1` for every nonempty group. -/
theorem mondrian_conformal_coverage_empty_calib {Ω X Y K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] [MeasurableSingletonClass K] [DecidableEq K]
    (P : Measure Ω) [IsProbabilityMeasure P] (Yset : Set Y)
    (score : X → Y → ℝ) (g : X → Y → K)
    (XObs : Fin 1 → Ω → X) (YObs : Fin 1 → Ω → Y)
    (hY : ∀ᵐ ω ∂P, YObs (Fin.last 0) ω ∈ Yset)
    {k : K} (hk : P {ω | g (XObs (Fin.last 0) ω) (YObs (Fin.last 0) ω) = k} ≠ 0)
    (hg0 : Measurable (fun ω ↦ g (XObs (Fin.last 0) ω) (YObs (Fin.last 0) ω)))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    P[{ω | YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)} |
      {ω | g (XObs (Fin.last 0) ω) (YObs (Fin.last 0) ω) = k}] = 1 := by
  have hlevel : 0 < 1 - α := sub_pos.mpr hα.2
  have hcov_eq : ∀ᵐ ω ∂P, YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω) := by
    filter_upwards [hY] with ω hωY
    refine ⟨hωY, ?_⟩
    have hemp : mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω)
        (XObs (Fin.last 0) ω) (YObs (Fin.last 0) ω) = ∅ := Finset.eq_empty_of_forall_notMem
      fun i ↦ Fin.elim0 i
    rw [mondrianConformalQuantile_def, hemp, finsetConformalQuantile_empty _ hlevel]
    exact le_top
  let B : Set Ω := {ω | g (XObs (Fin.last 0) ω) (YObs (Fin.last 0) ω) = k}
  have hB : MeasurableSet B := hg0 (measurableSet_singleton k)
  have hsub : B ⊆ B ∩ {ω | YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)} ∪
      {ω | ¬ YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)} :=
    fun ω hBω ↦ by
      by_cases hC : YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)
      · exact Or.inl ⟨hBω, hC⟩
      · exact Or.inr hC
  have hP_le : P B ≤ P (B ∩ {ω | YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)}) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [ae_iff.mp hcov_eq, add_zero]
  have hP_ge : P (B ∩ {ω | YObs (Fin.last 0) ω ∈ mondrianConformalSet Yset score g
      (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) α (XObs (Fin.last 0) ω)}) ≤ P B :=
    measure_mono Set.inter_subset_left
  rw [cond_apply hB, le_antisymm hP_ge hP_le, ENNReal.inv_mul_cancel hk (measure_ne_top P B)]

/-- Constant-group reduction: when `g` takes a single value `PUnit.unit`, `mondrianConformalSet`
reduces identically to `conformalPredictionSet`. -/
theorem mondrian_conformal_punit_eq_split {X Y : Type*} {n : ℕ} (Yset : Set Y) (score : X → Y → ℝ)
    (XCalib : Fin n → X) (YCalib : Fin n → Y) (α : ℝ) (x : X) :
    mondrianConformalSet Yset score (fun _ _ ↦ PUnit.unit) XCalib YCalib α x =
      conformalPredictionSet Yset score
        (weightedConformalQuantile (conformalNormWeight fun _ : Fin n ↦ 1)
          (conformalTestWeight fun _ : Fin n ↦ 1)
          (fun i ↦ score (XCalib i) (YCalib i)) (1 - α)) x := by
  ext y
  simp [mondrianConformalQuantile_def, mondrianGroupIndices_def]

/-- Sharpness of exchangeability for Mondrian coverage: on `Fin 2 → Bool` with nonexchangeable
scores `(S_0, S_1) = (0, 1)` deterministically in a single group `0 : Bool`, conditional coverage
at `α = 1/2` is `0 < 1/2 = 1 - α`. -/
theorem exists_mondrian_nonexchangeable_undercoverage :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (score : Bool → Bool → ℝ) (g : Bool → Bool → Bool)
      (XObs YObs : Fin 2 → (Fin 2 → Bool) → Bool),
      P {ω | g (XObs (Fin.last 1) ω) (YObs (Fin.last 1) ω) = false} ≠ 0 ∧
      (P[|{ω | g (XObs (Fin.last 1) ω) (YObs (Fin.last 1) ω) = false}]).real
        {ω | YObs (Fin.last 1) ω ∈ mondrianConformalSet Set.univ score g
          (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) (1 / 2)
          (XObs (Fin.last 1) ω)} < 1 - (1 / 2 : ℝ) := by
  let P : Measure (Fin 2 → Bool) := Measure.dirac (fun _ ↦ false)
  have hP : IsProbabilityMeasure P := inferInstance
  let score : Bool → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let g : Bool → Bool → Bool := fun _ _ ↦ false
  let XObs : Fin 2 → (Fin 2 → Bool) → Bool := fun _ _ ↦ false
  let YObs : Fin 2 → (Fin 2 → Bool) → Bool := Fin.cases (fun _ ↦ false) (fun _ _ ↦ true)
  refine ⟨P, hP, score, g, XObs, YObs, ?_, ?_⟩
  · simp [P, g]
  · have hB : {ω : Fin 2 → Bool | g (XObs (Fin.last 1) ω) (YObs (Fin.last 1) ω) = false} =
        Set.univ := by ext ω; simp [g]
    rw [hB, cond_univ]
    have hset : {ω : Fin 2 → Bool | YObs (Fin.last 1) ω ∈ mondrianConformalSet Set.univ score g
        (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω) (1 / 2)
        (XObs (Fin.last 1) ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        mem_mondrianConformalSet_iff, Set.mem_univ, true_and, not_le]
      have hY1 : YObs (Fin.last 1) ω = true := rfl
      have hI : mondrianGroupIndices g (fun i ↦ XObs i.castSucc ω) (fun i ↦ YObs i.castSucc ω)
          (XObs (Fin.last 1) ω) (YObs (Fin.last 1) ω) = Finset.univ := by
        ext i; fin_cases i; simp [g]
      rw [mondrianConformalQuantile_def, hI, finsetConformalQuantile_univ]
      have hq : weightedConformalQuantile (conformalNormWeight fun _ : Fin 1 ↦ 1)
          (conformalTestWeight fun _ : Fin 1 ↦ 1)
          (fun i ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) (1 - 1 / 2) = (0 : EReal) := by
        rw [show (fun i : Fin 1 ↦ score (XObs i.castSucc ω) (YObs i.castSucc ω)) =
            (fun _ : Fin 1 ↦ (0 : ℝ)) by ext i; fin_cases i; simp [score, YObs]]
        exact weightedConformalQuantile_fin_one (by norm_num) (by
          simp [conformalNormWeight_const_one]; norm_num)
      rw [hq]
      simp only [score, hY1, ↓reduceIte]
      exact EReal.coe_lt_coe_iff.mpr zero_lt_one
    rw [hset, measureReal_empty]
    norm_num

end BaseAndSharpness

end Statistics
