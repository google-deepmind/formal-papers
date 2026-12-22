module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Finset.Powerset

/-!
# Finite-Population Moments, Sample Variance Consistency, and Portmanteau Conditioning

Textbook probability and asymptotic theory for complete randomization (simple random sampling
without replacement) over finite populations, together with varying-space Portmanteau conditioning
transfer for convergence in probability and distribution:
1. Complete randomization measure (`armSet`, `creCompl`, `creAssignmentSet`, `creFinset`,
   `creSubsetMeasure`), cardinality, probability measure, finite-sum integral, and arm symmetry.
2. Finite-population and arm sample statistics (`fpMean`, `fpCov`, `fpVar`, `fpMaxSq`, `armMean`,
   `armCov`, `armVar`, `fpDiffInMeans`, `neymanVar`, `neymanCov`, `neymanCentered`), Cauchy–Schwarz,
   quadratic expansions, nonnegativity, and centered-sum representations.
3. Exact finite-population moments under complete randomization: inclusion probabilities, bilinear
   second moment of zero-sum arrays, unbiasedness, and exact variances/covariances.
4. Chebyshev `o_p(1)` consistency of `armMean`, `armCov`, `armVar`, and the conservative Neyman
   variance estimator ratio.
5. Varying-space Portmanteau conditioning transfer for `o_p(1)` and `TendstoInDistribution`.

## Main declarations

* `ProbabilityTheory.armSet`, `ProbabilityTheory.creCompl`, `ProbabilityTheory.creAssignmentSet`,
  `ProbabilityTheory.creFinset`, `ProbabilityTheory.creSubsetMeasure`,
  `ProbabilityTheory.map_creCompl_creSubsetMeasure`.
* `ProbabilityTheory.fpMean`, `ProbabilityTheory.fpCov`, `ProbabilityTheory.fpVar`,
  `ProbabilityTheory.fpMaxSq`, `ProbabilityTheory.armMean`, `ProbabilityTheory.armCov`,
  `ProbabilityTheory.armVar`, `ProbabilityTheory.fpDiffInMeans`, `ProbabilityTheory.neymanVar`,
  `ProbabilityTheory.neymanCov`, `ProbabilityTheory.neymanCentered`,
  `ProbabilityTheory.neymanVar_eq_sum_sq_centered`.
* `ProbabilityTheory.creSubsetMeasure_apply_mem_true`,
  `ProbabilityTheory.creSubsetMeasure_apply_mem_pair_true`,
  `ProbabilityTheory.integral_sum_armSet_true`,
  `ProbabilityTheory.integral_mul_sum_armSet_true_of_sum_eq_zero`,
  `ProbabilityTheory.integral_sq_sum_armSet_true_of_sum_eq_zero`,
  `ProbabilityTheory.integral_diffInMeans_creSubsetMeasure`,
  `ProbabilityTheory.integral_mul_sub_diffInMeans_creSubsetMeasure`,
  `ProbabilityTheory.integral_sq_sub_diffInMeans_creSubsetMeasure`.
* `ProbabilityTheory.creSubsetMeasure_real_abs_ge_le`,
  `ProbabilityTheory.integral_sq_sub_armMean_mul_le`,
  `ProbabilityTheory.integral_sq_sub_armMean_sq_le`,
  `ProbabilityTheory.tendsto_creSubsetMeasure_armMean_sub_ge`,
  `ProbabilityTheory.tendsto_creSubsetMeasure_armCov_sub_ge`,
  `ProbabilityTheory.tendsto_creSubsetMeasure_armVar_sub_ge`,
  `ProbabilityTheory.tendsto_creSubsetMeasure_neymanVarEst_div_ge`.
* `ProbabilityTheory.tendsto_cond_measureReal_of_tendsto_zero`,
  `ProbabilityTheory.tendstoInDistribution_cond_of_tendstoInDistribution_prod_eventually`,
  `ProbabilityTheory.tendstoInDistribution_cond_of_tendstoInDistribution_prod`.

## References

* Zhen Zhong, Per Johansson, Junni L. Zhang, *A Two-stage Inference Procedure for Sample Local
  Average Treatment Effects in Randomized Experiments*, arXiv:2409.13300 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Complete Randomization Measure and Complement Symmetry -/

/-- The subset of units in a finite population `ι` assigned to arm `z : Bool` under `Z`. -/
def armSet {ι : Type*} [Fintype ι] (Z : ι → Bool) (z : Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ Z i = z
lemma armSet_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (z : Bool) :
    armSet Z z = Finset.univ.filter fun i ↦ Z i = z := by rfl
@[simp] theorem mem_armSet {ι : Type*} [Fintype ι] {Z : ι → Bool} {z : Bool} {i : ι} :
    i ∈ armSet Z z ↔ Z i = z := by simp [armSet]
/-- The treatment (`true`) and control (`false`) arm subsets of any assignment `Z` are disjoint. -/
theorem disjoint_armSet_true_false {ι : Type*} [Fintype ι] (Z : ι → Bool) :
    Disjoint (armSet Z true) (armSet Z false) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by simp [h₁] at h₂
/-- The cardinalities of `armSet Z z` and `armSet Z (!z)` sum to `Fintype.card ι`. -/
theorem card_armSet_add_card_armSet_not {ι : Type*} [Fintype ι] (Z : ι → Bool) (z : Bool) :
    (armSet Z z).card + (armSet Z (!z)).card = Fintype.card ι := by
  have hnot : armSet Z (!z) = Finset.univ.filter (fun i ↦ ¬Z i = z) := by
    ext i; simp only [mem_armSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases Z i <;> cases z <;> decide
  rw [hnot, armSet_def, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Pointwise arm-flipping involution mapping `Z : ι → Bool` to `i ↦ !Z i`. -/
def creCompl {ι : Type*} (Z : ι → Bool) : ι → Bool := fun i ↦ !Z i
lemma creCompl_def {ι : Type*} (Z : ι → Bool) : creCompl Z = fun i ↦ !Z i := by rfl
@[simp] theorem creCompl_apply {ι : Type*} (Z : ι → Bool) (i : ι) : creCompl Z i = !Z i := by rfl
@[simp] theorem creCompl_creCompl {ι : Type*} (Z : ι → Bool) : creCompl (creCompl Z) = Z := by
  ext i; simp
/-- The arm-flipping map `creCompl` is an involution on `ι → Bool`. -/
theorem creCompl_involutive (ι : Type*) : Function.Involutive (creCompl (ι := ι)) :=
  creCompl_creCompl
/-- The arm-flipping involution `creCompl` is measurable. -/
theorem measurable_creCompl (ι : Type*) : Measurable (creCompl (ι := ι)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_of_countable (!·)).comp (measurable_pi_apply i)
@[simp] theorem armSet_creCompl {ι : Type*} [Fintype ι] (Z : ι → Bool) (z : Bool) :
    armSet (creCompl Z) z = armSet Z (!z) := by
  ext i; simp only [mem_armSet, creCompl_apply]; cases Z i <;> cases z <;> decide

/-- Set of complete-randomization assignments on `ι` placing `n₁` units into treatment (`true`). -/
def creAssignmentSet (ι : Type*) [Fintype ι] (n₁ : ℕ) : Set (ι → Bool) :=
  {Z : ι → Bool | (Finset.univ.filter (fun i ↦ Z i = true)).card = n₁}
lemma creAssignmentSet_def (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    creAssignmentSet ι n₁ = {Z : ι → Bool | (Finset.univ.filter (fun i ↦ Z i = true)).card = n₁} :=
  by rfl
@[simp] theorem mem_creAssignmentSet {ι : Type*} [Fintype ι] {n₁ : ℕ} {Z : ι → Bool} :
    Z ∈ creAssignmentSet ι n₁ ↔ (armSet Z true).card = n₁ := by rfl
/-- Every assignment in `creAssignmentSet ι n₁` assigns `Fintype.card ι - n₁` units to `false`. -/
theorem card_armSet_false_of_mem_creAssignmentSet {ι : Type*} [Fintype ι] {n₁ : ℕ} {Z : ι → Bool}
    (hZ : Z ∈ creAssignmentSet ι n₁) : (armSet Z false).card = Fintype.card ι - n₁ := by
  have hsum := card_armSet_add_card_armSet_not Z true
  rw [mem_creAssignmentSet.mp hZ, Bool.not_true] at hsum; omega

/-- Finset of complete-randomization assignments on `ι` with `n₁` treated units. -/
def creFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (n₁ : ℕ) : Finset (ι → Bool) :=
  Finset.univ.filter fun Z ↦ (armSet Z true).card = n₁
lemma creFinset_def (ι : Type*) [Fintype ι] [DecidableEq ι] (n₁ : ℕ) :
    creFinset ι n₁ = Finset.univ.filter fun Z ↦ (armSet Z true).card = n₁ := by rfl
@[simp] theorem mem_creFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ : ℕ} {Z : ι → Bool} :
    Z ∈ creFinset ι n₁ ↔ (armSet Z true).card = n₁ := by simp [creFinset]
@[simp] theorem coe_creFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (n₁ : ℕ) :
    (creFinset ι n₁ : Set (ι → Bool)) = creAssignmentSet ι n₁ := by ext Z; simp
/-- `(creFinset ι n₁).card = (Fintype.card ι).choose n₁`. -/
theorem card_creFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (n₁ : ℕ) :
    (creFinset ι n₁).card = (Fintype.card ι).choose n₁ := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun Z _ ↦ armSet Z true)
    (fun Z hZ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, mem_creFinset.mp hZ⟩)
    (fun Z₁ _ Z₂ _ h_eq ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.mp h_eq i; simp only [mem_armSet] at hi
      cases h₁ : Z₁ i <;> cases h₂ : Z₂ i <;> simp_all)
    fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp⟩
  rw [mem_creFinset, show armSet (fun i ↦ decide (i ∈ s)) true = s by ext i; simp,
    (Finset.mem_powersetCard.mp hs).2]
/-- `creAssignmentSet ι n₁` is finite for every finite type `ι` and `n₁ : ℕ`. -/
theorem finite_creAssignmentSet (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    (creAssignmentSet ι n₁).Finite := by classical exact Set.toFinite _
/-- `Nat.card (creAssignmentSet ι n₁) = (Fintype.card ι).choose n₁`. -/
theorem card_creAssignmentSet (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    Nat.card (creAssignmentSet ι n₁) = (Fintype.card ι).choose n₁ := by
  classical rw [← coe_creFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_creFinset]
/-- When `n₁ ≤ Fintype.card ι`, `creFinset ι n₁` is nonempty. -/
theorem nonempty_creFinset_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) : (creFinset ι n₁).Nonempty :=
  Finset.card_pos.mp (by rw [card_creFinset]; exact Nat.choose_pos h)
/-- When `n₁ ≤ Fintype.card ι`, `creAssignmentSet ι n₁` is nonempty. -/
theorem nonempty_creAssignmentSet_of_le {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) : (creAssignmentSet ι n₁).Nonempty := by
  classical rw [← coe_creFinset]; exact (nonempty_creFinset_of_le h).to_set
private lemma creAssignmentSet_eq_empty_of_lt {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : Fintype.card ι < n₁) : creAssignmentSet ι n₁ = ∅ := by
  ext Z; simp only [Set.mem_empty_iff_false, iff_false]; intro hZ
  have hle := Finset.card_le_univ (armSet Z true); rw [mem_creAssignmentSet.mp hZ] at hle; omega
/-- Complete randomization (simple random sampling without replacement) measure on `ι → Bool`,
defined as the uniform counting measure on `creAssignmentSet ι n₁`. -/
noncomputable def creSubsetMeasure (ι : Type*) [Fintype ι] (n₁ : ℕ) : Measure (ι → Bool) :=
  uniformOn (creAssignmentSet ι n₁)
lemma creSubsetMeasure_def (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    creSubsetMeasure ι n₁ = uniformOn (creAssignmentSet ι n₁) := by rfl
/-- `creSubsetMeasure ι n₁` is either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasure_creSubsetMeasure (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    IsZeroOrProbabilityMeasure (creSubsetMeasure ι n₁) := by
  rw [creSubsetMeasure_def]; infer_instance
/-- When `n₁ ≤ Fintype.card ι`, `creSubsetMeasure ι n₁` is a probability measure. -/
theorem isProbabilityMeasure_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) : IsProbabilityMeasure (creSubsetMeasure ι n₁) := by
  rw [creSubsetMeasure_def]
  exact isProbabilityMeasure_uniformOn (finite_creAssignmentSet ι n₁)
    (nonempty_creAssignmentSet_of_le h)
/-- Almost every assignment under `creSubsetMeasure ι n₁` assigns `n₁` units to `true`. -/
theorem ae_card_true_creSubsetMeasure (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    ∀ᵐ Z ∂creSubsetMeasure ι n₁, (armSet Z true).card = n₁ := by
  rw [creSubsetMeasure_def]; exact ae_cond_mem (finite_creAssignmentSet ι n₁).measurableSet
/-- Almost every assignment under `creSubsetMeasure ι n₁` assigns `card ι - n₁` units to `false`. -/
theorem ae_card_false_creSubsetMeasure (ι : Type*) [Fintype ι] (n₁ : ℕ) :
    ∀ᵐ Z ∂creSubsetMeasure ι n₁, (armSet Z false).card = Fintype.card ι - n₁ :=
  (ae_card_true_creSubsetMeasure ι n₁).mono fun _ hZ ↦
    card_armSet_false_of_mem_creAssignmentSet (mem_creAssignmentSet.mpr hZ)
/-- Every Banach-space-valued function on `ι → Bool` is Bochner integrable under
`creSubsetMeasure ι n₁`. -/
theorem integrable_creSubsetMeasure {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (n₁ : ℕ)
    (f : (ι → Bool) → E) : Integrable f (creSubsetMeasure ι n₁) := by
  classical exact Integrable.of_finite
/-- Real-valued probability of an event `S` under `creSubsetMeasure ι n₁`. -/
theorem creSubsetMeasure_real_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (n₁ : ℕ)
    (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    (creSubsetMeasure ι n₁).real S =
      (((creFinset ι n₁).filter (· ∈ S)).card : ℝ) / ((Fintype.card ι).choose n₁ : ℝ) := by
  have hval : creSubsetMeasure ι n₁ S =
      (((creFinset ι n₁).filter (· ∈ S)).card : ℝ≥0∞) / ((Fintype.card ι).choose n₁ : ℝ≥0∞) := by
    rw [creSubsetMeasure_def, ← coe_creFinset]
    conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset (ι → Bool)) : Set _) by
      ext Z; simp]
    rw [uniformOn_apply_finset,
      show creFinset ι n₁ ∩ Finset.univ.filter (· ∈ S) = (creFinset ι n₁).filter (· ∈ S) by
        ext Z; simp, card_creFinset]
  rw [Measure.real, hval, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
/-- Exact finite-sum expectation formula under `creSubsetMeasure ι n₁`. -/
theorem integral_creSubsetMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (n₁ : ℕ)
    (f : (ι → Bool) → ℝ) : ∫ Z, f Z ∂creSubsetMeasure ι n₁ =
      (∑ Z ∈ creFinset ι n₁, f Z) / ((Fintype.card ι).choose n₁ : ℝ) := by
  rcases le_or_gt n₁ (Fintype.card ι) with hle | hgt
  · have hm : ∀ Z, (creSubsetMeasure ι n₁).real {Z} =
        if Z ∈ creFinset ι n₁ then ((Fintype.card ι).choose n₁ : ℝ)⁻¹ else 0 := fun Z ↦ by
      rw [creSubsetMeasure_real_apply]; split_ifs with hZ
      · rw [show (creFinset ι n₁).filter (· ∈ ({Z} : Set _)) = {Z} by
          ext W; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hZ, h⟩⟩]; simp [div_eq_mul_inv]
      · rw [show (creFinset ι n₁).filter (· ∈ ({Z} : Set _)) = ∅ by
          ext W; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.notMem_empty,
            iff_false, not_and]; intro hW hWZ; exact hZ (hWZ ▸ hW)]; simp
    rw [integral_fintype (integrable_creSubsetMeasure n₁ f)]
    simp_rw [hm, smul_eq_mul, ite_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, inv_mul_eq_div]
  · have hemp : creFinset ι n₁ = ∅ := by
      rw [← Finset.coe_eq_empty, coe_creFinset, creAssignmentSet_eq_empty_of_lt hgt]
    rw [creSubsetMeasure_def, creAssignmentSet_eq_empty_of_lt hgt, uniformOn_empty_meas,
      integral_zero_measure, hemp, Finset.sum_empty, zero_div]
/-- Complement symmetry: pushing `creSubsetMeasure ι n₁` forward along `creCompl` yields
`creSubsetMeasure ι (Fintype.card ι - n₁)` whenever `n₁ ≤ Fintype.card ι`. -/
theorem map_creCompl_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) :
    (creSubsetMeasure ι n₁).map creCompl = creSubsetMeasure ι (Fintype.card ι - n₁) := by
  classical
  ext S hS
  rw [Measure.map_apply (measurable_creCompl ι) hS, creSubsetMeasure_def, creSubsetMeasure_def,
    uniformOn, uniformOn, cond_apply (finite_creAssignmentSet ι n₁).measurableSet,
    cond_apply (finite_creAssignmentSet ι (Fintype.card ι - n₁)).measurableSet,
    show Measure.count (creAssignmentSet ι n₁) = ((Fintype.card ι).choose n₁ : ℝ≥0∞) by
      rw [← coe_creFinset, Measure.count_apply_finset, card_creFinset],
    show Measure.count (creAssignmentSet ι (Fintype.card ι - n₁)) =
        ((Fintype.card ι).choose n₁ : ℝ≥0∞) by
      rw [← coe_creFinset, Measure.count_apply_finset, card_creFinset, Nat.choose_symm h]]
  congr 1
  let A : Finset (ι → Bool) := (creFinset ι n₁).filter (fun Z ↦ creCompl Z ∈ S)
  let B : Finset (ι → Bool) := (creFinset ι (Fintype.card ι - n₁)).filter (· ∈ S)
  have hAB : A.image creCompl = B := by
    ext Z; simp only [Finset.mem_image, Finset.mem_filter, mem_creFinset, A, B]
    refine ⟨?_, fun ⟨hZ, hZS⟩ ↦ ⟨creCompl Z, ⟨?_, by simpa using hZS⟩, creCompl_creCompl Z⟩⟩
    · rintro ⟨W, ⟨hW, hWS⟩, rfl⟩; have hsum := card_armSet_add_card_armSet_not W true
      exact ⟨by simp only [armSet_creCompl, Bool.not_true] at hsum ⊢; omega, hWS⟩
    · have hsum := card_armSet_add_card_armSet_not Z true
      simp only [armSet_creCompl, Bool.not_true] at hsum ⊢; omega
  rw [show creAssignmentSet ι n₁ ∩ creCompl ⁻¹' S = (A : Set (ι → Bool)) by ext Z; simp [A],
    show creAssignmentSet ι (Fintype.card ι - n₁) ∩ S = (B : Set (ι → Bool)) by ext Z; simp [B],
    Measure.count_apply_finset, Measure.count_apply_finset, ← hAB,
    Finset.card_image_of_injective _ (creCompl_involutive ι).injective]
/-- Complement symmetry for integrals under `creSubsetMeasure ι n₁`. -/
theorem integral_creCompl_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) (f : (ι → Bool) → ℝ) :
    ∫ Z, f (creCompl Z) ∂creSubsetMeasure ι n₁ =
      ∫ Z, f Z ∂creSubsetMeasure ι (Fintype.card ι - n₁) := by
  classical
  rw [← map_creCompl_creSubsetMeasure h, integral_map (measurable_creCompl ι).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]

/-! ### 2. Finite-Population and Arm Sample Statistics -/

/-- Finite-population mean `(∑ i, q i) / card ι` of `q : ι → ℝ`. -/
noncomputable def fpMean {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  (∑ i : ι, q i) / (Fintype.card ι : ℝ)
lemma fpMean_def {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    fpMean q = (∑ i : ι, q i) / (Fintype.card ι : ℝ) := by rfl
/-- Centered values `q i - fpMean q` sum to zero over `ι`. -/
theorem sum_sub_fpMean {ι : Type*} [Fintype ι] (q : ι → ℝ) : ∑ i : ι, (q i - fpMean q) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fpMean_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
/-- Linearity of `fpMean` under subtraction. -/
theorem fpMean_sub {ι : Type*} [Fintype ι] (q r : ι → ℝ) :
    fpMean (fun i ↦ q i - r i) = fpMean q - fpMean r := by
  rw [fpMean_def, Finset.sum_sub_distrib, sub_div, fpMean_def, fpMean_def]
/-- Homogeneity of `fpMean` under scalar multiplication. -/
theorem fpMean_smul {ι : Type*} [Fintype ι] (c : ℝ) (q : ι → ℝ) :
    fpMean (c • q) = c * fpMean q := by
  simp only [fpMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Finite-population covariance with Bessel denominator `card ι - 1`. -/
noncomputable def fpCov {ι : Type*} [Fintype ι] (q r : ι → ℝ) : ℝ :=
  (∑ i : ι, (q i - fpMean q) * (r i - fpMean r)) / ((Fintype.card ι : ℝ) - 1)
lemma fpCov_def {ι : Type*} [Fintype ι] (q r : ι → ℝ) :
    fpCov q r = (∑ i : ι, (q i - fpMean q) * (r i - fpMean r)) / ((Fintype.card ι : ℝ) - 1) :=
  by rfl
/-- Finite-population variance `fpCov q q`. -/
noncomputable def fpVar {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ := fpCov q q
lemma fpVar_def {ι : Type*} [Fintype ι] (q : ι → ℝ) : fpVar q = fpCov q q := by rfl
/-- Symmetry of `fpCov`. -/
theorem fpCov_comm {ι : Type*} [Fintype ι] (q r : ι → ℝ) : fpCov q r = fpCov r q := by
  simp only [fpCov_def, mul_comm]
/-- Left scalar linearity of `fpCov`. -/
theorem fpCov_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (q r : ι → ℝ) :
    fpCov (c • q) r = c * fpCov q r := by
  have ht : ∀ i : ι, ((c • q) i - fpMean (c • q)) * (r i - fpMean r) =
      c * ((q i - fpMean q) * (r i - fpMean r)) := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, fpMean_smul]; ring
  simp only [fpCov_def, ht, ← Finset.mul_sum, mul_div_assoc]
/-- Right scalar linearity of `fpCov`. -/
theorem fpCov_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (q r : ι → ℝ) :
    fpCov q (c • r) = c * fpCov q r := by rw [fpCov_comm, fpCov_smul_left, fpCov_comm]
/-- Sum-of-squares formula for `fpVar`. -/
theorem fpVar_eq_sum_sq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    fpVar q = (∑ i : ι, (q i - fpMean q) ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
  simp only [fpVar_def, fpCov_def, sq]
private lemma sum_sq_sub_fpMean {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    ∑ i : ι, (q i - fpMean q) ^ 2 =
      (∑ i : ι, (q i) ^ 2) - (Fintype.card ι : ℝ) * (fpMean q) ^ 2 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show ∑ i : ι, q i = (Fintype.card ι : ℝ) * fpMean q by rw [fpMean_def, mul_div_cancel₀ _ hc]]
    ring
/-- Finite-population variance is nonnegative. -/
theorem fpVar_nonneg {ι : Type*} [Fintype ι] (q : ι → ℝ) : 0 ≤ fpVar q := by
  rw [fpVar_eq_sum_sq]; rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · interval_cases hc : Fintype.card ι
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp
    · simp
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast le_of_lt hge))
/-- Cauchy–Schwarz inequality: `|fpCov q r| ≤ √(fpVar q) * √(fpVar r)`. -/
theorem fpCov_abs_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (q r : ι → ℝ) :
    |fpCov q r| ≤ √(fpVar q) * √(fpVar r) := by
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hzero : fpCov q r = 0 := by
      interval_cases hc : Fintype.card ι
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp [fpCov_def]
      · simp [fpCov_def, hc]
    simp [hzero, Real.sqrt_nonneg, mul_nonneg]
  · have hd : 0 < (Fintype.card ι : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hge)
    rw [fpCov_def, fpVar_eq_sum_sq, fpVar_eq_sum_sq, abs_div, abs_of_pos hd,
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      div_mul_div_comm, ← Real.sqrt_mul hd.le, Real.sqrt_mul_self hd.le]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hd.le
    simpa [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i ↦ |q i - fpMean q|) (fun i ↦ |r i - fpMean r|)

/-- Maximum squared value `max_{i ∈ ι} (u i)^2` (`0` when empty). -/
noncomputable def fpMaxSq {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ Real.toNNReal ((u i) ^ 2) : ℝ≥0) : ℝ)
lemma fpMaxSq_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    fpMaxSq u = ((Finset.univ.sup fun i : ι ↦ Real.toNNReal ((u i) ^ 2) : ℝ≥0) : ℝ) := by rfl
/-- `fpMaxSq u` is nonnegative. -/
theorem fpMaxSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ fpMaxSq u := NNReal.coe_nonneg _
/-- `(u i)^2` is bounded above by `fpMaxSq u` for every `i : ι`. -/
theorem sq_le_fpMaxSq {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) : (u i) ^ 2 ≤ fpMaxSq u := by
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun j : ι ↦ Real.toNNReal ((u j) ^ 2)) (Finset.mem_univ i))
  rwa [Real.coe_toNNReal _ (sq_nonneg _)] at h
@[simp] theorem fpMaxSq_le_iff {ι : Type*} [Fintype ι] {u : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    fpMaxSq u ≤ M ↔ ∀ i : ι, (u i) ^ 2 ≤ M := by
  refine ⟨fun h i ↦ (sq_le_fpMaxSq u i).trans h, fun h ↦ ?_⟩
  rw [fpMaxSq_def, ← Real.coe_toNNReal M hM, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ ↦ Real.toNNReal_le_toNNReal (h i)
private lemma fpVar_le_two_mul_fpMaxSq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    fpVar q ≤ 2 * fpMaxSq (fun i ↦ q i - fpMean q) := by
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · have hzero : fpVar q = 0 := by
      interval_cases hc : Fintype.card ι
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp [fpVar_eq_sum_sq]
      · simp [fpVar_eq_sum_sq, hc]
    rw [hzero]; exact mul_nonneg zero_le_two (fpMaxSq_nonneg _)
  · rw [fpVar_eq_sum_sq, div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hge))]
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hge
    have hsum : ∑ i : ι, (q i - fpMean q) ^ 2 ≤
        (Fintype.card ι : ℝ) * fpMaxSq (fun j ↦ q j - fpMean q) :=
      (Finset.sum_le_sum fun i _ ↦ sq_le_fpMaxSq (fun j ↦ q j - fpMean q) i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    exact hsum.trans (by nlinarith [fpMaxSq_nonneg (fun i ↦ q i - fpMean q)])

/-- Sample mean on arm `z : Bool` under assignment `Z : ι → Bool`. -/
noncomputable def armMean {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) : ℝ :=
  (∑ i ∈ armSet Z z, q i) / ((armSet Z z).card : ℝ)
lemma armMean_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    armMean Z q z = (∑ i ∈ armSet Z z, q i) / ((armSet Z z).card : ℝ) := by rfl
@[simp] theorem armMean_creCompl {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    armMean (creCompl Z) q z = armMean Z q (!z) := by simp [armMean_def]
/-- Linearity of `armMean` under subtraction. -/
theorem armMean_sub {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (z : Bool) :
    armMean Z (q - r) z = armMean Z q z - armMean Z r z := by
  simp only [armMean_def, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
/-- Homogeneity of `armMean` under scalar multiplication. -/
theorem armMean_smul {ι : Type*} [Fintype ι] (Z : ι → Bool) (c : ℝ) (q : ι → ℝ) (z : Bool) :
    armMean Z (c • q) z = c * armMean Z q z := by
  simp only [armMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Sample covariance on arm `z : Bool` with Bessel denominator `(armSet Z z).card - 1`. -/
noncomputable def armCov {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (z : Bool) : ℝ :=
  (∑ i ∈ armSet Z z, (q i - armMean Z q z) * (r i - armMean Z r z)) / (((armSet Z z).card : ℝ) - 1)
lemma armCov_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (z : Bool) :
    armCov Z q r z = (∑ i ∈ armSet Z z, (q i - armMean Z q z) * (r i - armMean Z r z)) /
      (((armSet Z z).card : ℝ) - 1) := by rfl
/-- Sample variance `armCov Z q q z` on arm `z : Bool`. -/
noncomputable def armVar {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) : ℝ :=
  armCov Z q q z
lemma armVar_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    armVar Z q z = armCov Z q q z := by rfl
@[simp] theorem armCov_creCompl {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (z : Bool) :
    armCov (creCompl Z) q r z = armCov Z q r (!z) := by simp [armCov_def]
@[simp] theorem armVar_creCompl {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    armVar (creCompl Z) q z = armVar Z q (!z) := by simp [armVar_def]
/-- Symmetry of `armCov`. -/
theorem armCov_comm {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (z : Bool) :
    armCov Z q r z = armCov Z r q z := by simp only [armCov_def, mul_comm]
/-- Sample covariance with a constant right argument vanishes. -/
theorem armCov_const_right {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (c : ℝ) (z : Bool) :
    armCov Z q (fun _ ↦ c) z = 0 := by
  rcases (armSet Z z).eq_empty_or_nonempty with hemp | hne
  · simp [armCov_def, hemp]
  · have hm : armMean Z (fun _ ↦ c) z = c := by
      simp [armMean_def, nsmul_eq_mul,
        mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    simp [armCov_def, hm]
/-- Left subtraction linearity of `armCov`. -/
theorem armCov_sub_left {ι : Type*} [Fintype ι] (Z : ι → Bool) (q₁ q₂ r : ι → ℝ) (z : Bool) :
    armCov Z (q₁ - q₂) r z = armCov Z q₁ r z - armCov Z q₂ r z := by
  have ht : ∀ i ∈ armSet Z z, ((q₁ - q₂) i - armMean Z (q₁ - q₂) z) * (r i - armMean Z r z) =
      (q₁ i - armMean Z q₁ z) * (r i - armMean Z r z) -
        (q₂ i - armMean Z q₂ z) * (r i - armMean Z r z) := fun i _ ↦ by
    rw [Pi.sub_apply, armMean_sub]; ring
  rw [armCov_def, Finset.sum_congr rfl ht, Finset.sum_sub_distrib, sub_div, ← armCov_def,
    ← armCov_def]
/-- Right subtraction linearity of `armCov`. -/
theorem armCov_sub_right {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r₁ r₂ : ι → ℝ) (z : Bool) :
    armCov Z q (r₁ - r₂) z = armCov Z q r₁ z - armCov Z q r₂ z := by
  rw [armCov_comm, armCov_sub_left, armCov_comm Z r₁ q z, armCov_comm Z r₂ q z]
/-- Subtracting `r` from a constant negates `armCov`. -/
theorem armCov_const_sub_right {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (c : ℝ)
    (z : Bool) : armCov Z q (fun i ↦ c - r i) z = -armCov Z q r z := by
  change armCov Z q ((fun _ ↦ c) - r) z = -armCov Z q r z
  rw [armCov_sub_right, armCov_const_right, zero_sub]
/-- Left scalar linearity of `armCov`. -/
theorem armCov_smul_left {ι : Type*} [Fintype ι] (Z : ι → Bool) (c : ℝ) (q r : ι → ℝ) (z : Bool) :
    armCov Z (c • q) r z = c * armCov Z q r z := by
  have ht : ∀ i ∈ armSet Z z, ((c • q) i - armMean Z (c • q) z) * (r i - armMean Z r z) =
      c * ((q i - armMean Z q z) * (r i - armMean Z r z)) := fun i _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, armMean_smul]; ring
  rw [armCov_def, Finset.sum_congr rfl ht, ← Finset.mul_sum, mul_div_assoc, ← armCov_def]
/-- Right scalar linearity of `armCov`. -/
theorem armCov_smul_right {ι : Type*} [Fintype ι] (Z : ι → Bool) (c : ℝ) (q r : ι → ℝ) (z : Bool) :
    armCov Z q (c • r) z = c * armCov Z q r z := by
  rw [armCov_comm, armCov_smul_left, armCov_comm]
/-- Sum-of-squares formula for `armVar`. -/
theorem armVar_eq_sum_sq {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    armVar Z q z =
      (∑ i ∈ armSet Z z, (q i - armMean Z q z) ^ 2) / (((armSet Z z).card : ℝ) - 1) := by
  simp only [armVar_def, armCov_def, sq]
/-- Arm sample variance is nonnegative. -/
theorem armVar_nonneg {ι : Type*} [Fintype ι] (Z : ι → Bool) (q : ι → ℝ) (z : Bool) :
    0 ≤ armVar Z q z := by
  rw [armVar_eq_sum_sq]; rcases lt_or_ge (armSet Z z).card 2 with hlt | hge
  · interval_cases hc : (armSet Z z).card
    · rw [Finset.card_eq_zero.mp hc]; simp
    · simp
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast le_of_lt hge))
/-- Quadratic expansion of `armVar Z (q - c • r) z`. -/
theorem armVar_sub_smul {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ) (c : ℝ) (z : Bool) :
    armVar Z (q - c • r) z = armVar Z q z - 2 * c * armCov Z q r z + c ^ 2 * armVar Z r z := by
  rw [armVar_def, armCov_sub_left, armCov_sub_right, armCov_sub_right, armCov_smul_left,
    armCov_smul_right, armCov_smul_left, armCov_smul_right, armCov_comm Z r q z, armVar_def,
    armVar_def]; ring
/-- Cauchy–Schwarz inequality: `|armCov Z q r z| ≤ √(armVar Z q z) * √(armVar Z r z)`. -/
theorem armCov_abs_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (Z : ι → Bool) (q r : ι → ℝ)
    (z : Bool) : |armCov Z q r z| ≤ √(armVar Z q z) * √(armVar Z r z) := by
  rcases lt_or_ge (armSet Z z).card 2 with hlt | hge
  · have hzero : armCov Z q r z = 0 := by
      interval_cases hc : (armSet Z z).card
      · rw [armCov_def, Finset.card_eq_zero.mp hc]; simp
      · rw [armCov_def, hc]; simp
    simp [hzero, Real.sqrt_nonneg, mul_nonneg]
  · have hd : 0 < ((armSet Z z).card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hge)
    rw [armCov_def, armVar_eq_sum_sq, armVar_eq_sum_sq, abs_div, abs_of_pos hd,
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      div_mul_div_comm, ← Real.sqrt_mul hd.le, Real.sqrt_mul_self hd.le]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hd.le
    simpa [abs_mul, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (armSet Z z)
      (fun i ↦ |q i - armMean Z q z|) (fun i ↦ |r i - armMean Z r z|)

/-- Difference-in-means estimator `armMean Z q₁ true - armMean Z q₀ false`. -/
noncomputable def fpDiffInMeans {ι : Type*} [Fintype ι] (Z : ι → Bool) (q₁ q₀ : ι → ℝ) : ℝ :=
  armMean Z q₁ true - armMean Z q₀ false
lemma fpDiffInMeans_def {ι : Type*} [Fintype ι] (Z : ι → Bool) (q₁ q₀ : ι → ℝ) :
    fpDiffInMeans Z q₁ q₀ = armMean Z q₁ true - armMean Z q₀ false := by rfl
/-- Neyman finite-population variance of `fpDiffInMeans` under complete randomization. -/
noncomputable def neymanVar {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) : ℝ :=
  fpVar q₁ / (n₁ : ℝ) + fpVar q₀ / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
    fpVar (fun i ↦ q₁ i - q₀ i) / (Fintype.card ι : ℝ)
lemma neymanVar_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) :
    neymanVar n₁ q₁ q₀ = fpVar q₁ / (n₁ : ℝ) + fpVar q₀ / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
      fpVar (fun i ↦ q₁ i - q₀ i) / (Fintype.card ι : ℝ) := by rfl
/-- Neyman finite-population covariance between `fpDiffInMeans Z q₁ q₀` and
`fpDiffInMeans Z r₁ r₀`. -/
noncomputable def neymanCov {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ r₁ r₀ : ι → ℝ) : ℝ :=
  fpCov q₁ r₁ / (n₁ : ℝ) + fpCov q₀ r₀ / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
    fpCov (fun i ↦ q₁ i - q₀ i) (fun i ↦ r₁ i - r₀ i) / (Fintype.card ι : ℝ)
lemma neymanCov_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    neymanCov n₁ q₁ q₀ r₁ r₀ =
      fpCov q₁ r₁ / (n₁ : ℝ) + fpCov q₀ r₀ / ((Fintype.card ι - n₁ : ℕ) : ℝ) -
        fpCov (fun i ↦ q₁ i - q₀ i) (fun i ↦ r₁ i - r₀ i) / (Fintype.card ι : ℝ) := by rfl
/-- Unit-level centered influence score `(q₁ i - fpMean q₁) / n₁ + (q₀ i - fpMean q₀) / n₀`. -/
noncomputable def neymanCentered {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) (i : ι) : ℝ :=
  (q₁ i - fpMean q₁) / (n₁ : ℝ) + (q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ)
lemma neymanCentered_def {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) :
    neymanCentered n₁ q₁ q₀ = fun i ↦
      (q₁ i - fpMean q₁) / (n₁ : ℝ) + (q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ) :=
  by rfl
@[simp] theorem neymanCentered_apply {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) (i : ι) :
    neymanCentered n₁ q₁ q₀ i =
      (q₁ i - fpMean q₁) / (n₁ : ℝ) + (q₀ i - fpMean q₀) / ((Fintype.card ι - n₁ : ℕ) : ℝ) :=
  by rfl
/-- `neymanCentered n₁ q₁ q₀` sums to zero across `ι`. -/
theorem sum_neymanCentered {ι : Type*} [Fintype ι] (n₁ : ℕ) (q₁ q₀ : ι → ℝ) :
    ∑ i : ι, neymanCentered n₁ q₁ q₀ i = 0 := by
  simp_rw [neymanCentered_apply, Finset.sum_add_distrib, ← Finset.sum_div, sum_sub_fpMean,
    zero_div, add_zero]
/-- On `creAssignmentSet ι n₁`, the centered difference-in-means equals the treated-arm sum of
`neymanCentered n₁ q₁ q₀`. -/
theorem diffInMeans_sub_eq_sum_armSet_true {ι : Type*} [Fintype ι] {n₁ : ℕ} {Z : ι → Bool}
    (hn₁ : 0 < n₁) (hn₀ : n₁ < Fintype.card ι) (hZ : Z ∈ creAssignmentSet ι n₁) (q₁ q₀ : ι → ℝ) :
    fpDiffInMeans Z q₁ q₀ - (fpMean q₁ - fpMean q₀) =
      ∑ i ∈ armSet Z true, neymanCentered n₁ q₁ q₀ i := by
  classical
  have hc₁ : (armSet Z true).card = n₁ := mem_creAssignmentSet.mp hZ
  have hc₀ : (armSet Z false).card = Fintype.card ι - n₁ :=
    card_armSet_false_of_mem_creAssignmentSet hZ
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hn₀_ne : ((Fintype.card ι - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum₀ : ∑ i ∈ armSet Z false, (q₀ i - fpMean q₀) =
      -∑ i ∈ armSet Z true, (q₀ i - fpMean q₀) := by
    have htot := sum_sub_fpMean q₀
    rw [← show armSet Z true ∪ armSet Z false = Finset.univ by
      ext i; simp only [Finset.mem_union, mem_armSet, Finset.mem_univ, iff_true]
      cases Z i <;> simp, Finset.sum_union (disjoint_armSet_true_false Z)] at htot; linarith
  have harm₁ : armMean Z q₁ true - fpMean q₁ =
      (∑ i ∈ armSet Z true, (q₁ i - fpMean q₁)) / (n₁ : ℝ) := by
    rw [armMean_def, hc₁, Finset.sum_sub_distrib, Finset.sum_const, hc₁, nsmul_eq_mul]; field_simp
  have harm₀ : armMean Z q₀ false - fpMean q₀ =
      (∑ i ∈ armSet Z false, (q₀ i - fpMean q₀)) / ((Fintype.card ι - n₁ : ℕ) : ℝ) := by
    rw [armMean_def, hc₀, Finset.sum_sub_distrib, Finset.sum_const, hc₀, nsmul_eq_mul]; field_simp
  rw [fpDiffInMeans_def, show armMean Z q₁ true - armMean Z q₀ false - (fpMean q₁ - fpMean q₀) =
    (armMean Z q₁ true - fpMean q₁) - (armMean Z q₀ false - fpMean q₀) by ring,
    harm₁, harm₀, hsum₀, neg_div, sub_neg_eq_add]
  simp_rw [neymanCentered_apply, Finset.sum_add_distrib, ← Finset.sum_div]
/-- Bilinear centered-sum representation of `neymanCov`. -/
theorem neymanCov_eq_sum_mul_centered {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    neymanCov n₁ q₁ q₀ r₁ r₀ = ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
      ∑ i : ι, neymanCentered n₁ q₁ q₀ i * neymanCentered n₁ r₁ r₀ i := by
  set N : ℝ := (Fintype.card ι : ℝ); set m₁ : ℝ := (n₁ : ℝ)
  set m₀ : ℝ := ((Fintype.card ι - n₁ : ℕ) : ℝ)
  have hm₁ : m₁ ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hm₀ : m₀ ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : N - 1 ≠ 0 :=
    sub_ne_zero.mpr (by dsimp [N]; exact_mod_cast (show 1 < Fintype.card ι by omega).ne')
  have hadd : m₁ + m₀ = N := by dsimp [m₁, m₀, N]; exact_mod_cast Nat.add_sub_of_le hn₀.le
  have hpt : ∀ i : ι, (m₁ * m₀ / N) * (neymanCentered n₁ q₁ q₀ i * neymanCentered n₁ r₁ r₀ i) =
      (q₁ i - fpMean q₁) * (r₁ i - fpMean r₁) / m₁ +
        (q₀ i - fpMean q₀) * (r₀ i - fpMean r₀) / m₀ -
        ((q₁ i - q₀ i) - fpMean (fun j ↦ q₁ j - q₀ j)) *
          ((r₁ i - r₀ i) - fpMean (fun j ↦ r₁ j - r₀ j)) / N := fun i ↦ by
    rw [neymanCentered_apply, neymanCentered_apply, fpMean_sub, fpMean_sub]
    change (m₁ * m₀ / N) * (((q₁ i - fpMean q₁) / m₁ + (q₀ i - fpMean q₀) / m₀) *
      ((r₁ i - fpMean r₁) / m₁ + (r₀ i - fpMean r₀) / m₀)) = _; field_simp; rw [← hadd]; ring
  rw [neymanCov_def, fpCov_def, fpCov_def, fpCov_def,
    show ((∑ i : ι, (q₁ i - fpMean q₁) * (r₁ i - fpMean r₁)) / (N - 1)) / m₁ +
        ((∑ i : ι, (q₀ i - fpMean q₀) * (r₀ i - fpMean r₀)) / (N - 1)) / m₀ -
        ((∑ i : ι, ((q₁ i - q₀ i) - fpMean (fun j ↦ q₁ j - q₀ j)) *
          ((r₁ i - r₀ i) - fpMean (fun j ↦ r₁ j - r₀ j))) / (N - 1)) / N =
        (∑ i : ι, ((q₁ i - fpMean q₁) * (r₁ i - fpMean r₁) / m₁ +
          (q₀ i - fpMean q₀) * (r₀ i - fpMean r₀) / m₀ -
          ((q₁ i - q₀ i) - fpMean (fun j ↦ q₁ j - q₀ j)) *
            ((r₁ i - r₀ i) - fpMean (fun j ↦ r₁ j - r₀ j)) / N)) / (N - 1) by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]; ring]
  simp_rw [← hpt, ← Finset.mul_sum]; field_simp
/-- Quadratic centered-sum representation of `neymanVar`. -/
theorem neymanVar_eq_sum_sq_centered {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : ι → ℝ) :
    neymanVar n₁ q₁ q₀ = ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
      ∑ i : ι, (neymanCentered n₁ q₁ q₀ i) ^ 2 := by
  have h := neymanCov_eq_sum_mul_centered hn₁ hn₀ q₁ q₀ q₁ q₀
  simp only [neymanCov_def, ← fpVar_def, ← neymanVar_def, ← sq] at h; exact h
/-- For `0 < n₁ < Fintype.card ι`, `neymanVar n₁ q₁ q₀` is nonnegative. -/
theorem neymanVar_nonneg {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : ι → ℝ) : 0 ≤ neymanVar n₁ q₁ q₀ := by
  rw [neymanVar_eq_sum_sq_centered hn₁ hn₀]
  have hN1 : 0 < (Fintype.card ι : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card ι by omega))
  exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) hN1.le)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 3. Exact Finite-Population Moments Under Complete Randomization -/

private lemma card_creFinset_filter_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ : ℕ}
    (s : Finset ι) (hs : s.card ≤ n₁) :
    ((creFinset ι n₁).filter (fun Z ↦ s ⊆ armSet Z true)).card =
      (Fintype.card ι - s.card).choose (n₁ - s.card) := by
  rw [← show (Finset.univ \ s).card = Fintype.card ι - s.card by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ],
    ← Finset.card_powersetCard]
  refine Finset.card_bij (fun Z _ ↦ armSet Z true \ s) ?_ ?_ ?_
  · intro Z hZ; rcases Finset.mem_filter.mp hZ with ⟨hZc, hsub⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
      (Subset.refl s), by rw [Finset.card_sdiff_of_subset hsub, mem_creFinset.mp hZc]⟩
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    have hs₁ := (Finset.mem_filter.mp hZ₁).2; have hs₂ := (Finset.mem_filter.mp hZ₂).2
    funext x; by_cases hxs : x ∈ s
    · rw [mem_armSet.mp (hs₁ hxs), mem_armSet.mp (hs₂ hxs)]
    · have hx := Finset.ext_iff.mp heq x; simp only [Finset.mem_sdiff, mem_armSet] at hx
      cases h₁ : Z₁ x <;> cases h₂ : Z₂ x <;> simp_all
  · intro t ht; rcases Finset.mem_powersetCard.mp ht with ⟨htsub, htcard⟩
    have hdisj : Disjoint s t :=
      Finset.disjoint_left.mpr fun x hxs hxt ↦ (Finset.mem_sdiff.mp (htsub hxt)).2 hxs
    let Z : ι → Bool := fun x ↦ decide (x ∈ s ∪ t)
    have hZset : armSet Z true = s ∪ t := by ext x; simp [Z]
    refine ⟨Z, Finset.mem_filter.mpr ⟨?_, fun x hx ↦ mem_armSet.mpr (by simp [Z, hx])⟩,
      by rw [hZset, Finset.union_sdiff_cancel_left hdisj]⟩
    rw [mem_creFinset, hZset, Finset.card_union_of_disjoint hdisj, htcard]; omega
private lemma card_creFinset_filter_mem_true {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ : ℕ}
    (i : ι) : ((creFinset ι n₁).filter (fun Z ↦ Z i = true)).card * Fintype.card ι =
      n₁ * (Fintype.card ι).choose n₁ := by
  have hN_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rcases eq_or_ne n₁ 0 with rfl | hn₁
  · have hemp : (creFinset ι 0).filter (fun Z ↦ Z i = true) = ∅ := by
      ext Z; simp only [Finset.mem_filter, mem_creFinset, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro h0 hZi; exact Finset.notMem_empty i (h0 ▸ mem_armSet.mpr hZi)
    simp [hemp]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₁
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    rw [show (creFinset ι (k + 1)).filter (fun Z ↦ Z i = true) =
        (creFinset ι (k + 1)).filter (fun Z ↦ ({i} : Finset ι) ⊆ armSet Z true) by
      ext Z; simp [Finset.singleton_subset_iff],
      card_creFinset_filter_subset ({i} : Finset ι) (by simp), Finset.card_singleton, hm,
      Nat.add_sub_cancel]
    have hch := Nat.add_one_mul_choose_eq m k
    change m.choose k * (m + 1) = (k + 1) * (m + 1).choose (k + 1); linarith
/-- Single-unit inclusion probability (`ℝ`-valued) under complete randomization. -/
theorem creSubsetMeasure_real_mem_true {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) (i : ι) :
    (creSubsetMeasure ι n₁).real {Z | Z i = true} = (n₁ : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  rw [creSubsetMeasure_real_apply, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne')]
  exact_mod_cast card_creFinset_filter_mem_true (n₁ := n₁) i
/-- Single-unit inclusion probability (`ℝ≥0∞`-valued) under complete randomization. -/
theorem creSubsetMeasure_apply_mem_true {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) (i : ι) :
    creSubsetMeasure ι n₁ {Z | Z i = true} = (n₁ : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) := by
  have hreal := creSubsetMeasure_real_mem_true h i; rw [Measure.real] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
private lemma card_creFinset_filter_mem_pair_true {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ : ℕ}
    {i j : ι} (hij : i ≠ j) :
    ((creFinset ι n₁).filter (fun Z ↦ Z i = true ∧ Z j = true)).card *
        (Fintype.card ι * (Fintype.card ι - 1)) =
      n₁ * (n₁ - 1) * (Fintype.card ι).choose n₁ := by
  have hN2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  rcases lt_or_ge n₁ 2 with hlt2 | hge2
  · have hemp : (creFinset ι n₁).filter (fun Z ↦ Z i = true ∧ Z j = true) = ∅ := by
      ext Z; simp only [Finset.mem_filter, mem_creFinset, Finset.notMem_empty, iff_false, not_and]
      intro hcard hZi hZj
      have h2 : 2 ≤ (armSet Z true).card := by
        simpa [Finset.card_pair hij] using Finset.card_le_card
          (show ({i, j} : Finset ι) ⊆ armSet Z true by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact mem_armSet.mpr hZi
            · rw [Finset.mem_singleton.mp hx']; exact mem_armSet.mpr hZj)
      omega
    have hprod : n₁ * (n₁ - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with rfl | rfl <;> rfl
    simp [hemp, hprod]
  · obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 2 := ⟨n₁ - 2, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
    rw [show (creFinset ι (k + 2)).filter (fun Z ↦ Z i = true ∧ Z j = true) =
        (creFinset ι (k + 2)).filter (fun Z ↦ ({i, j} : Finset ι) ⊆ armSet Z true) by
      ext Z; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff],
      card_creFinset_filter_subset ({i, j} : Finset ι) (by rw [Finset.card_pair hij]; omega),
      Finset.card_pair hij, hm]
    have h1 := Nat.add_one_mul_choose_eq m k; have h2 := Nat.add_one_mul_choose_eq (m + 1) (k + 1)
    change m.choose k * ((m + 2) * (m + 1)) = (k + 2) * (k + 1) * (m + 2).choose (k + 2); nlinarith
/-- Pairwise joint inclusion probability (`ℝ`-valued) under complete randomization. -/
theorem creSubsetMeasure_real_mem_pair_true {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    (creSubsetMeasure ι n₁).real {Z | Z i = true ∧ Z j = true} =
      ((n₁ : ℝ) * ((n₁ : ℝ) - 1)) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have hN_ge : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  rw [creSubsetMeasure_real_apply, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
    (mul_pos (by linarith) (by linarith)).ne']
  have hid : (((creFinset ι n₁).filter (fun Z ↦ Z i = true ∧ Z j = true)).card : ℝ) *
      ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)) =
        (n₁ : ℝ) * ((n₁ - 1 : ℕ) : ℝ) * ((Fintype.card ι).choose n₁ : ℝ) := by
    exact_mod_cast card_creFinset_filter_mem_pair_true (n₁ := n₁) hij
  rwa [Nat.cast_sub (by linarith [Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩]), Nat.cast_one,
    show (n₁ : ℝ) * ((n₁ - 1 : ℕ) : ℝ) = (n₁ : ℝ) * ((n₁ : ℝ) - 1) by
      rcases eq_or_ne n₁ 0 with rfl | hn₁
      · simp
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn₁), Nat.cast_one]] at hid
/-- Pairwise joint inclusion probability (`ℝ≥0∞`-valued) under complete randomization. -/
theorem creSubsetMeasure_apply_mem_pair_true {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    creSubsetMeasure ι n₁ {Z | Z i = true ∧ Z j = true} =
      ((n₁ : ℝ≥0∞) * ((n₁ - 1 : ℕ) : ℝ≥0∞)) /
        ((Fintype.card ι : ℝ≥0∞) * ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞)) := by
  have hN_ge : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hreal := creSubsetMeasure_real_mem_pair_true h hij; rw [Measure.real] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal,
    ENNReal.ofReal_div_of_pos (mul_pos (by linarith) (by linarith)),
    show (n₁ : ℝ) * ((n₁ : ℝ) - 1) = (n₁ : ℝ) * ((n₁ - 1 : ℕ) : ℝ) by
      rcases eq_or_ne n₁ 0 with rfl | hn₁
      · simp
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn₁), Nat.cast_one],
    show (Fintype.card ι : ℝ) - 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by linarith [Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩]), Nat.cast_one],
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
/-- Exact expectation of a treated-arm sum `∑ i ∈ armSet Z true, c i`. -/
theorem integral_sum_armSet_true {ι : Type*} [Fintype ι] {n₁ : ℕ} (h : n₁ ≤ Fintype.card ι)
    (c : ι → ℝ) : ∫ Z, (∑ i ∈ armSet Z true, c i) ∂creSubsetMeasure ι n₁ =
      ((n₁ : ℝ) / (Fintype.card ι : ℝ)) * ∑ i : ι, c i := by
  have hrewrite : ∀ Z : ι → Bool, ∑ i ∈ armSet Z true, c i =
      ∑ i : ι, ({W : ι → Bool | W i = true}).indicator (fun _ ↦ c i) Z := fun Z ↦ by
    rw [armSet_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hZi : Z i = true <;> simp [hZi]
  simp_rw [hrewrite, integral_finsetSum Finset.univ fun i _ ↦ integrable_creSubsetMeasure n₁ _,
    integral_indicator_const _ MeasurableSet.of_discrete, creSubsetMeasure_real_mem_true h,
    smul_eq_mul, ← Finset.mul_sum]
/-- Exact bilinear second moment of treated-arm sums for zero-sum population arrays `c` and `d`. -/
theorem integral_mul_sum_armSet_true_of_sum_eq_zero {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) {c d : ι → ℝ} (hc : ∑ i : ι, c i = 0) (hd : ∑ i : ι, d i = 0) :
    ∫ Z, (∑ i ∈ armSet Z true, c i) * (∑ j ∈ armSet Z true, d j) ∂creSubsetMeasure ι n₁ =
      ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * ∑ i : ι, c i * d i := by
  classical
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · interval_cases hcι : Fintype.card ι
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcι; simp [Finset.eq_empty_of_isEmpty]
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcι
      have hc0 : ∀ x : ι, c x = 0 := fun x ↦ by
        have huniv : (Finset.univ : Finset ι) = {i₀} := by ext y; simp [hi₀ y]
        rw [hi₀ x]; simpa [huniv] using hc
      simp [hc0]
  · have hexpand : ∀ Z : ι → Bool, (∑ i ∈ armSet Z true, c i) * (∑ j ∈ armSet Z true, d j) =
        ∑ i : ι, ({W : ι → Bool | W i = true}).indicator (fun _ ↦ c i * d i) Z +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            ({W : ι → Bool | W i = true ∧ W j = true}).indicator (fun _ ↦ c i * d j) Z := fun Z ↦ by
      rw [armSet_def, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
      · by_cases hZi : Z i = true <;> simp [hZi]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hZi : Z i = true <;> by_cases hZj : Z j = true <;> simp [hZi, hZj]
    simp_rw [hexpand]
    rw [integral_add (integrable_creSubsetMeasure n₁ _) (integrable_creSubsetMeasure n₁ _),
      integral_finsetSum _ (fun _ _ ↦ integrable_creSubsetMeasure n₁ _),
      integral_finsetSum _ (fun _ _ ↦ integrable_creSubsetMeasure n₁ _)]
    have hdiag : ∀ i : ι, ∫ Z, ({W : ι → Bool | W i = true}).indicator (fun _ ↦ c i * d i) Z
        ∂creSubsetMeasure ι n₁ = ((n₁ : ℝ) / (Fintype.card ι : ℝ)) * (c i * d i) := fun i ↦ by
      rw [integral_indicator_const _ MeasurableSet.of_discrete, creSubsetMeasure_real_mem_true h i,
        smul_eq_mul]
    have hoff : ∀ i : ι, ∫ Z, (∑ j ∈ Finset.univ.erase i,
        ({W : ι → Bool | W i = true ∧ W j = true}).indicator (fun _ ↦ c i * d j) Z)
        ∂creSubsetMeasure ι n₁ = -(((n₁ : ℝ) * ((n₁ : ℝ) - 1)) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * (c i * d i) := fun i ↦ by
      rw [integral_finsetSum _ (fun _ _ ↦ integrable_creSubsetMeasure n₁ _)]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ∫ Z, ({W : ι → Bool | W i = true ∧ W j = true}).indicator (fun _ ↦ c i * d j) Z
            ∂creSubsetMeasure ι n₁ = (((n₁ : ℝ) * ((n₁ : ℝ) - 1)) /
              ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * (c i * d j) := fun j hj ↦ by
        rw [integral_indicator_const _ MeasurableSet.of_discrete,
          creSubsetMeasure_real_mem_pair_true h (Finset.mem_erase.mp hj).1.symm, smul_eq_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ j ∈ Finset.univ.erase i, d j = -d i by
          linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]]; ring
    simp_rw [hdiag, hoff, ← Finset.mul_sum]
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hge
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.cast_sub h]; field_simp; ring
/-- Exact second moment of a treated-arm sum `∑ i ∈ armSet Z true, c i` for a zero-sum array. -/
theorem integral_sq_sum_armSet_true_of_sum_eq_zero {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∑ i : ι, c i = 0) :
    ∫ Z, (∑ i ∈ armSet Z true, c i) ^ 2 ∂creSubsetMeasure ι n₁ =
      ((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * ∑ i : ι, (c i) ^ 2 := by
  simpa only [sq] using integral_mul_sum_armSet_true_of_sum_eq_zero h hc hc
/-- Exact unbiasedness of the treated sample mean under complete randomization. -/
theorem integral_armMean_true {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ ≤ Fintype.card ι) (q : ι → ℝ) :
    ∫ Z, armMean Z q true ∂creSubsetMeasure ι n₁ = fpMean q := by
  have hae : (fun Z ↦ armMean Z q true) =ᵐ[creSubsetMeasure ι n₁]
      fun Z ↦ (∑ i ∈ armSet Z true, q i) / (n₁ : ℝ) :=
    (ae_card_true_creSubsetMeasure ι n₁).mono fun Z hZ ↦ by dsimp only; rw [armMean_def, hZ]
  rw [integral_congr_ae hae, integral_div, integral_sum_armSet_true h, fpMean_def]
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'; field_simp
/-- Exact unbiasedness of the control sample mean under complete randomization. -/
theorem integral_armMean_false {ι : Type*} [Fintype ι] {n₁ : ℕ} (h : n₁ < Fintype.card ι)
    (q : ι → ℝ) : ∫ Z, armMean Z q false ∂creSubsetMeasure ι n₁ = fpMean q := by
  have hsym := integral_creCompl_creSubsetMeasure h.le (fun Z ↦ armMean Z q true)
  simp only [armMean_creCompl, Bool.not_true] at hsym
  exact hsym.trans (integral_armMean_true (Nat.sub_pos_of_lt h) (Nat.sub_le _ _) q)
/-- Exact unbiasedness of `fpDiffInMeans` under complete randomization. -/
theorem integral_diffInMeans_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : ι → ℝ) :
    ∫ Z, fpDiffInMeans Z q₁ q₀ ∂creSubsetMeasure ι n₁ = fpMean q₁ - fpMean q₀ := by
  simp_rw [fpDiffInMeans_def]
  rw [integral_sub (integrable_creSubsetMeasure n₁ _) (integrable_creSubsetMeasure n₁ _),
    integral_armMean_true hn₁ hn₀.le, integral_armMean_false hn₀]
/-- Exact covariance of centered treated sample means under complete randomization. -/
theorem integral_mul_sub_armMean_true {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ ≤ Fintype.card ι) (q r : ι → ℝ) :
    ∫ Z, (armMean Z q true - fpMean q) * (armMean Z r true - fpMean r) ∂creSubsetMeasure ι n₁ =
      (1 / (n₁ : ℝ) - 1 / (Fintype.card ι : ℝ)) * fpCov q r := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hsub : ∀ Z : ι → Bool, (armSet Z true).card = n₁ → ∀ s : ι → ℝ,
      armMean Z s true - fpMean s = (∑ i ∈ armSet Z true, (s i - fpMean s)) / (n₁ : ℝ) :=
    fun Z hZ s ↦ by
      rw [armMean_def, hZ, Finset.sum_sub_distrib, Finset.sum_const, hZ, nsmul_eq_mul]; field_simp
  have hae : (fun Z ↦ (armMean Z q true - fpMean q) * (armMean Z r true - fpMean r)) =ᵐ[
        creSubsetMeasure ι n₁] fun Z ↦ ((∑ i ∈ armSet Z true, (q i - fpMean q)) *
          (∑ j ∈ armSet Z true, (r j - fpMean r))) / ((n₁ : ℝ) ^ 2) :=
    (ae_card_true_creSubsetMeasure ι n₁).mono fun Z hZ ↦ by
      dsimp only; rw [hsub Z hZ q, hsub Z hZ r]; ring
  rw [integral_congr_ae hae, integral_div,
    integral_mul_sum_armSet_true_of_sum_eq_zero h (sum_sub_fpMean q) (sum_sub_fpMean r)]
  rcases lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · rw [show Fintype.card ι = 1 by omega, show n₁ = 1 by omega]; simp
  · have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hge
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
    rw [fpCov_def, Nat.cast_sub h]; field_simp
/-- Exact variance `(1 / n₁ - 1 / card ι) * fpVar q` of `armMean Z q true`. -/
theorem integral_sq_sub_armMean_true {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ ≤ Fintype.card ι) (q : ι → ℝ) :
    ∫ Z, (armMean Z q true - fpMean q) ^ 2 ∂creSubsetMeasure ι n₁ =
      (1 / (n₁ : ℝ) - 1 / (Fintype.card ι : ℝ)) * fpVar q := by
  simpa only [sq, fpVar_def] using integral_mul_sub_armMean_true hn₁ h q q
/-- Exact variance `(1 / (card ι - n₁) - 1 / card ι) * fpVar q` of `armMean Z q false`. -/
theorem integral_sq_sub_armMean_false {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (h : n₁ < Fintype.card ι) (q : ι → ℝ) :
    ∫ Z, (armMean Z q false - fpMean q) ^ 2 ∂creSubsetMeasure ι n₁ =
      (1 / ((Fintype.card ι - n₁ : ℕ) : ℝ) - 1 / (Fintype.card ι : ℝ)) * fpVar q := by
  have hsym := integral_creCompl_creSubsetMeasure h.le (fun Z ↦ (armMean Z q true - fpMean q) ^ 2)
  simp only [armMean_creCompl, Bool.not_true] at hsym
  exact hsym.trans (integral_sq_sub_armMean_true (Nat.sub_pos_of_lt h) (Nat.sub_le _ _) q)
/-- Exact covariance `neymanCov n₁ q₁ q₀ r₁ r₀` of two difference-in-means estimators. -/
theorem integral_mul_sub_diffInMeans_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    ∫ Z, (fpDiffInMeans Z q₁ q₀ - (fpMean q₁ - fpMean q₀)) *
        (fpDiffInMeans Z r₁ r₀ - (fpMean r₁ - fpMean r₀)) ∂creSubsetMeasure ι n₁ =
      neymanCov n₁ q₁ q₀ r₁ r₀ := by
  have hae : (fun Z ↦ (fpDiffInMeans Z q₁ q₀ - (fpMean q₁ - fpMean q₀)) *
        (fpDiffInMeans Z r₁ r₀ - (fpMean r₁ - fpMean r₀))) =ᵐ[creSubsetMeasure ι n₁]
      fun Z ↦ (∑ i ∈ armSet Z true, neymanCentered n₁ q₁ q₀ i) *
        (∑ j ∈ armSet Z true, neymanCentered n₁ r₁ r₀ j) :=
    (ae_card_true_creSubsetMeasure ι n₁).mono fun Z hZ ↦ by
      dsimp only; rw [diffInMeans_sub_eq_sum_armSet_true hn₁ hn₀ (mem_creAssignmentSet.mpr hZ),
        diffInMeans_sub_eq_sum_armSet_true hn₁ hn₀ (mem_creAssignmentSet.mpr hZ)]
  rw [integral_congr_ae hae, integral_mul_sum_armSet_true_of_sum_eq_zero hn₀.le
    (sum_neymanCentered n₁ q₁ q₀) (sum_neymanCentered n₁ r₁ r₀),
    ← neymanCov_eq_sum_mul_centered hn₁ hn₀]
/-- Exact variance `neymanVar n₁ q₁ q₀` of `fpDiffInMeans` under complete randomization. -/
theorem integral_sq_sub_diffInMeans_creSubsetMeasure {ι : Type*} [Fintype ι] {n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₀ : n₁ < Fintype.card ι) (q₁ q₀ : ι → ℝ) :
    ∫ Z, (fpDiffInMeans Z q₁ q₀ - (fpMean q₁ - fpMean q₀)) ^ 2 ∂creSubsetMeasure ι n₁ =
      neymanVar n₁ q₁ q₀ := by
  simpa only [sq, neymanVar_def, neymanCov_def, fpVar_def] using
    integral_mul_sub_diffInMeans_creSubsetMeasure hn₁ hn₀ q₁ q₀ q₁ q₀
/-! ### 4. Chebyshev Consistency for Sample Means, Variances, and Covariances -/
section ChebyshevConsistency
/-- `L²` Chebyshev tail inequality under `creSubsetMeasure ι n₁`. -/
theorem creSubsetMeasure_real_abs_ge_le {ι : Type*} [Fintype ι] (n₁ : ℕ) (f : (ι → Bool) → ℝ)
    {ε : ℝ} (hε : 0 < ε) : (creSubsetMeasure ι n₁).real {Z | ε ≤ |f Z|} ≤
      (∫ Z, (f Z) ^ 2 ∂creSubsetMeasure ι n₁) / ε ^ 2 := by
  classical
  have hp : ∀ Z : ι → Bool, ({W : ι → Bool | ε ≤ |f W|}).indicator (fun _ ↦ ε ^ 2) Z ≤ (f Z) ^ 2 :=
    fun Z ↦ by
      by_cases hZ : ε ≤ |f Z|
      · rw [Set.indicator_of_mem hZ]
        exact (sq_le_sq' (by linarith [abs_nonneg (f Z)]) hZ).trans_eq (sq_abs _)
      · rw [Set.indicator_of_notMem hZ]; exact sq_nonneg _
  have hint :=
    integral_mono (integrable_creSubsetMeasure n₁ _) (integrable_creSubsetMeasure n₁ _) hp
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at hint
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hint
/-- Exact `L²` variance bound for the treated-arm average of products `u i * v i`. -/
theorem integral_sq_sub_armMean_mul_le {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ ≤ Fintype.card ι) (hN : 2 ≤ Fintype.card ι) (u v : ι → ℝ) :
    ∫ Z, (armMean Z (fun i ↦ u i * v i) true - fpMean (fun i ↦ u i * v i)) ^ 2
        ∂creSubsetMeasure ι n₁ ≤
      (1 / (n₁ : ℝ)) * fpMaxSq u * ((∑ i : ι, (v i) ^ 2) / ((Fintype.card ι : ℝ) - 1)) := by
  rw [integral_sq_sub_armMean_true hn₁ h]
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hvar_le : fpVar (fun i ↦ u i * v i) ≤
      fpMaxSq u * ((∑ i : ι, (v i) ^ 2) / ((Fintype.card ι : ℝ) - 1)) := by
    rw [fpVar_eq_sum_sq, sum_sq_sub_fpMean, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((sub_le_self _ (by positivity)).trans ?_) (by linarith)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_le_fpMaxSq u i) (sq_nonneg (v i))
  calc (1 / (n₁ : ℝ) - 1 / (Fintype.card ι : ℝ)) * fpVar (fun i ↦ u i * v i)
      ≤ (1 / (n₁ : ℝ)) * fpVar (fun i ↦ u i * v i) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (fpVar_nonneg _)
    _ ≤ (1 / (n₁ : ℝ)) * (fpMaxSq u * ((∑ i : ι, (v i) ^ 2) / ((Fintype.card ι : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hvar_le (by positivity)
    _ = (1 / (n₁ : ℝ)) * fpMaxSq u * ((∑ i : ι, (v i) ^ 2) / ((Fintype.card ι : ℝ) - 1)) := by ring
/-- Exact `L²` variance bound for the treated-arm average of squares `(u i)^2`. -/
theorem integral_sq_sub_armMean_sq_le {ι : Type*} [Fintype ι] {n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ ≤ Fintype.card ι) (hN : 2 ≤ Fintype.card ι) (u : ι → ℝ) :
    ∫ Z, (armMean Z (fun i ↦ (u i) ^ 2) true - fpMean (fun i ↦ (u i) ^ 2)) ^ 2
        ∂creSubsetMeasure ι n₁ ≤
      (1 / (n₁ : ℝ)) * fpMaxSq u * ((∑ i : ι, (u i) ^ 2) / ((Fintype.card ι : ℝ) - 1)) := by
  simpa only [sq] using integral_sq_sub_armMean_mul_le hn₁ h hN u u
private lemma armMean_sub_const {ι : Type*} [Fintype ι] {Z : ι → Bool} {n_z : ℕ} {z : Bool}
    (hc : (armSet Z z).card = n_z) (hn_z : 0 < n_z) (q : ι → ℝ) (c : ℝ) :
    armMean Z (fun i ↦ q i - c) z = armMean Z q z - c := by
  have hn : (n_z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_z.ne'
  rw [armMean_def, hc, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, armMean_def, hc]
  field_simp
private lemma armCov_sub_fpCov_eq_centered {ι : Type*} [Fintype ι] {Z : ι → Bool} {n_z : ℕ}
    {z : Bool} (hc : (armSet Z z).card = n_z) (hn_z : 2 ≤ n_z) (hN : 2 ≤ Fintype.card ι)
    (q r : ι → ℝ) :
    let u : ι → ℝ := fun i ↦ q i - fpMean q
    let v : ι → ℝ := fun i ↦ r i - fpMean r
    armCov Z q r z - fpCov q r =
      ((n_z : ℝ) / ((n_z : ℝ) - 1)) *
        (armMean Z (fun i ↦ u i * v i) z - fpMean (fun i ↦ u i * v i)) -
      ((n_z : ℝ) / ((n_z : ℝ) - 1)) * (armMean Z u z * armMean Z v z) +
      ((n_z : ℝ) / ((n_z : ℝ) - 1) - (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        fpMean (fun i ↦ u i * v i) := by
  intro u v
  have hn2 : (2 : ℝ) ≤ (n_z : ℝ) := by exact_mod_cast hn_z
  have hN2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN
  have hn_ne : (n_z : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n_z : ℝ) - 1 ≠ 0 := by linarith
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hN1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hcov_num : ∑ i ∈ armSet Z z, (q i - armMean Z q z) * (r i - armMean Z r z) =
      (n_z : ℝ) * armMean Z (fun i ↦ u i * v i) z -
        (n_z : ℝ) * (armMean Z u z * armMean Z v z) := by
    have hexp : ∀ i ∈ armSet Z z, (q i - armMean Z q z) * (r i - armMean Z r z) =
        u i * v i - armMean Z u z * v i - u i * armMean Z v z + armMean Z u z * armMean Z v z :=
      fun i _ ↦ by
        rw [armMean_sub_const hc (by omega) q (fpMean q),
          armMean_sub_const hc (by omega) r (fpMean r)]; dsimp [u, v]; ring
    rw [Finset.sum_congr rfl hexp]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, hc, nsmul_eq_mul,
      show ∑ i ∈ armSet Z z, u i = (n_z : ℝ) * armMean Z u z by
        rw [armMean_def, hc, mul_div_cancel₀ _ hn_ne],
      show ∑ i ∈ armSet Z z, v i = (n_z : ℝ) * armMean Z v z by
        rw [armMean_def, hc, mul_div_cancel₀ _ hn_ne],
      show ∑ i ∈ armSet Z z, u i * v i = (n_z : ℝ) * armMean Z (fun i ↦ u i * v i) z by
        rw [armMean_def, hc, mul_div_cancel₀ _ hn_ne]]; ring
  have hfp : fpCov q r = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
      fpMean (fun i ↦ u i * v i) := by
    rw [fpCov_def, fpMean_def (fun i ↦ u i * v i)]; dsimp only [u, v]; field_simp
  rw [armCov_def, hc, hcov_num, hfp]; field_simp; ring
private lemma tendsto_creSubsetMeasure_armMean_sub_ge_true
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q : ∀ n, ι n → ℝ)
    (hn₁ : ∀ᶠ n in atTop, 0 < n₁ n) (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hvar : Tendsto (fun n ↦ fpVar (q n) / (n₁ n : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armMean Z (q n) true - fpMean (q n)|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa [zero_div] using hvar.div_const (ε ^ 2))
  filter_upwards [hn₁, hle] with n hn₁n hlen
  refine (creSubsetMeasure_real_abs_ge_le (n₁ n) _ hε).trans ?_
  rw [integral_sq_sub_armMean_true hn₁n hlen]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
    (fpVar_nonneg _)).trans_eq (by ring)) (sq_nonneg ε)

private lemma tendsto_creCompl_congr {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    {P : ∀ n, (ι n → Bool) → Prop} {Q : ∀ n, (ι n → Bool) → Prop}
    (hPQ : ∀ n Z, P n (creCompl Z) ↔ Q n Z)
    (hlim : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (Fintype.card (ι n) - n₁ n)).real
      {Z | P n Z}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real {Z | Q n Z}) atTop (𝓝 0) := by
  refine hlim.congr' ?_; classical
  filter_upwards [hle] with n hlen
  rw [← map_creCompl_creSubsetMeasure hlen, Measure.real,
    Measure.map_apply (measurable_creCompl (ι n)) MeasurableSet.of_discrete, ← Measure.real]
  congr 1; ext Z; exact hPQ n Z

/-- Chebyshev consistency of the arm sample mean under complete randomization. -/
theorem tendsto_creSubsetMeasure_armMean_sub_ge
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q : ∀ n, ι n → ℝ) (z : Bool)
    (hn_z : ∀ᶠ n in atTop, 0 < if z then n₁ n else Fintype.card (ι n) - n₁ n)
    (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hvar : Tendsto (fun n ↦ fpVar (q n) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armMean Z (q n) z - fpMean (q n)|}) atTop (𝓝 0) := by
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte] at hn_z hvar
    exact tendsto_creCompl_congr n₁ hle (fun n Z ↦ by simp)
      (tendsto_creSubsetMeasure_armMean_sub_ge_true (fun n ↦ Fintype.card (ι n) - n₁ n) q
        hn_z (.of_forall fun n ↦ Nat.sub_le _ _) hvar hε)
  · simp only [↓reduceIte] at hn_z hvar
    exact tendsto_creSubsetMeasure_armMean_sub_ge_true n₁ q hn_z hle hvar hε

private lemma tendsto_inv_sub_one_mul_sqrt_max_zero
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (u : ∀ n, ι n → ℝ) (M : ℝ)
    (hn₁ : Tendsto n₁ atTop atTop)
    (hmax : Tendsto (fun n ↦ fpMaxSq (u n) / (n₁ n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (2 / ((n₁ n : ℝ) - 1)) * √(2 * fpMaxSq (u n) * M)) atTop (𝓝 0) := by
  have h2 : ∀ᶠ n in atTop, 2 ≤ n₁ n := hn₁.eventually (eventually_ge_atTop 2)
  have hrat : Tendsto (fun n ↦ (n₁ n : ℝ) / (((n₁ n : ℝ) - 1) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
      (by simpa [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat.comp hn₁).const_mul (4 : ℝ))
    filter_upwards [h2] with n h2n; have hge2 : (2 : ℝ) ≤ (n₁ n : ℝ) := by exact_mod_cast h2n
    rw [← one_div, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
    nlinarith
  have hsq : Tendsto (fun n ↦ (2 / ((n₁ n : ℝ) - 1)) ^ 2 * (2 * fpMaxSq (u n) * M))
      atTop (𝓝 0) := by
    refine (by simpa using ((hmax.const_mul (8 * M)).mul hrat) :
      Tendsto (fun n ↦ (8 * M) * (fpMaxSq (u n) / (n₁ n : ℝ)) *
        ((n₁ n : ℝ) / (((n₁ n : ℝ) - 1) ^ 2))) atTop (𝓝 0)).congr' ?_
    filter_upwards [h2] with n h2n
    have hn_ne : (n₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
  have hrt : Tendsto (fun n ↦ √((2 / ((n₁ n : ℝ) - 1)) ^ 2 * (2 * fpMaxSq (u n) * M)))
      atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h0; exact h0
  refine hrt.congr' ?_
  filter_upwards [h2] with n h2n; have hge2 : (2 : ℝ) ≤ (n₁ n : ℝ) := by exact_mod_cast h2n
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg zero_le_two (by linarith))]
private lemma tendsto_creSubsetMeasure_armCov_sub_ge_true
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q r : ∀ n, ι n → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop) (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hmax : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) / (n₁ n : ℝ)) atTop (𝓝 0))
    {M : ℝ} (hvar_r : ∀ᶠ n in atTop, fpVar (r n) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armCov Z (q n) (r n) true - fpCov (q n) (r n)|}) atTop (𝓝 0) := by
  let u : ∀ n, ι n → ℝ := fun n i ↦ q n i - fpMean (q n)
  let v : ∀ n, ι n → ℝ := fun n i ↦ r n i - fpMean (r n)
  have h2 : ∀ᶠ n in atTop, 2 ≤ n₁ n := hn₁.eventually (eventually_ge_atTop 2)
  have hN2 : ∀ᶠ n in atTop, 2 ≤ Fintype.card (ι n) := h2.mp (hle.mono fun n hlen h2n ↦ by omega)
  have hvar_q_div : Tendsto (fun n ↦ fpVar (q n) / (n₁ n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))
      (.of_forall fun n ↦ div_le_div_of_nonneg_right (fpVar_le_two_mul_fpMaxSq (q n))
        (Nat.cast_nonneg _)) (by simpa [mul_div_assoc] using hmax.const_mul 2)
  have hvar_r_div : Tendsto (fun n ↦ fpVar (r n) / (n₁ n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _)) ?_
      (by simpa [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat.comp hn₁).const_mul M)
    filter_upwards [hvar_r] with n hvn
    exact (div_le_div_of_nonneg_right hvn (Nat.cast_nonneg _)).trans_eq (by ring)
  have hP1 : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε / 6 ≤ |armMean Z (fun i ↦ u n i * v n i) true -
        fpMean (fun i ↦ u n i * v n i)|}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa [zero_mul, zero_div] using (hmax.mul_const M).div_const ((ε / 6) ^ 2))
    filter_upwards [h2, hle, hN2, hvar_r] with n h2n hlen hN2n hvn
    refine (creSubsetMeasure_real_abs_ge_le (n₁ n) _ (by positivity)).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hstep := integral_sq_sub_armMean_mul_le (by omega) hlen hN2n (u n) (v n)
    rw [show (∑ i : ι n, (v n i) ^ 2) / ((Fintype.card (ι n) : ℝ) - 1) = fpVar (r n) by
      rw [fpVar_eq_sum_sq]] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left hvn
      (div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))).trans_eq' (by ring))
  have hP2 := tendsto_creSubsetMeasure_armMean_sub_ge_true n₁ q
    (h2.mono fun _ h ↦ by omega) hle hvar_q_div (Real.sqrt_pos.mpr (by positivity)) (ε := √(ε / 6))
  have hP3 := tendsto_creSubsetMeasure_armMean_sub_ge_true n₁ r
    (h2.mono fun _ h ↦ by omega) hle hvar_r_div (Real.sqrt_pos.mpr (by positivity)) (ε := √(ε / 6))
  have hdet : ∀ᶠ n in atTop,
      |((n₁ n : ℝ) / ((n₁ n : ℝ) - 1) - (Fintype.card (ι n) : ℝ) /
          ((Fintype.card (ι n) : ℝ) - 1)) * fpMean (fun i ↦ u n i * v n i)| ≤ ε / 3 := by
    filter_upwards [h2, hle, hN2, hvar_r,
      (Metric.tendsto_nhds.mp (tendsto_inv_sub_one_mul_sqrt_max_zero n₁ u M hn₁ hmax)) (ε / 3)
        (by positivity)] with n h2n hlen hN2n hvn hlt
    have hge2 : (2 : ℝ) ≤ (n₁ n : ℝ) := by exact_mod_cast h2n
    have hN_ge : (n₁ n : ℝ) ≤ (Fintype.card (ι n) : ℝ) := by exact_mod_cast hlen
    have hn1 : (n₁ n : ℝ) - 1 ≠ 0 := by linarith
    have hN1 : (Fintype.card (ι n) : ℝ) - 1 ≠ 0 := by linarith
    have h1n : (n₁ n : ℝ) / ((n₁ n : ℝ) - 1) = 1 + 1 / ((n₁ n : ℝ) - 1) := by field_simp; ring
    have hdiff_nonneg : 0 ≤ (n₁ n : ℝ) / ((n₁ n : ℝ) - 1) -
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) := by
      rw [h1n, show (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) =
        1 + 1 / ((Fintype.card (ι n) : ℝ) - 1) by field_simp; ring]
      linarith [one_div_le_one_div_of_le (show (0 : ℝ) < (n₁ n : ℝ) - 1 by linarith)
        (show (n₁ n : ℝ) - 1 ≤ (Fintype.card (ι n) : ℝ) - 1 by linarith)]
    have hdiff_le : (n₁ n : ℝ) / ((n₁ n : ℝ) - 1) -
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) ≤ 1 / ((n₁ n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      linarith
    have hmean_abs : |fpMean (fun i ↦ u n i * v n i)| ≤ √(2 * fpMaxSq (u n) * M) := by
      rw [show fpMean (fun i ↦ u n i * v n i) =
          (((Fintype.card (ι n) : ℝ) - 1) / (Fintype.card (ι n) : ℝ)) * fpCov (q n) (r n) by
        rw [fpMean_def (fun i ↦ u n i * v n i), fpCov_def]; dsimp only [u, v]; field_simp,
        abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      calc (((Fintype.card (ι n) : ℝ) - 1) / (Fintype.card (ι n) : ℝ)) * |fpCov (q n) (r n)|
          ≤ |fpCov (q n) (r n)| :=
            mul_le_of_le_one_left (abs_nonneg _) (by rw [div_le_one (by linarith)]; linarith)
        _ ≤ √(fpVar (q n)) * √(fpVar (r n)) := fpCov_abs_le_sqrt_mul_sqrt _ _
        _ ≤ √(2 * fpMaxSq (u n)) * √M := mul_le_mul
            (Real.sqrt_le_sqrt (fpVar_le_two_mul_fpMaxSq (q n))) (Real.sqrt_le_sqrt hvn)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = √(2 * fpMaxSq (u n) * M) :=
            (Real.sqrt_mul (mul_nonneg zero_le_two (fpMaxSq_nonneg _)) M).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (div_nonneg zero_le_two (by linarith)) (Real.sqrt_nonneg _))] at hlt
    rw [abs_mul, abs_of_nonneg hdiff_nonneg]
    exact (mul_le_mul hdiff_le hmean_abs (abs_nonneg _)
        (div_nonneg zero_le_one (by linarith))).trans
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right one_le_two (by linarith))
        (Real.sqrt_nonneg _)).trans hlt.le)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hP1.add hP2).add hP3)
  filter_upwards [h2, hle, hN2, hdet] with n h2n hlen hN2n hdetn
  let A₁ : Set (ι n → Bool) :=
    {Z | ε / 6 ≤ |armMean Z (fun i ↦ u n i * v n i) true - fpMean (fun i ↦ u n i * v n i)|}
  let A₂ : Set (ι n → Bool) := {Z | √(ε / 6) ≤ |armMean Z (q n) true - fpMean (q n)|}
  let A₃ : Set (ι n → Bool) := {Z | √(ε / 6) ≤ |armMean Z (r n) true - fpMean (r n)|}
  let B : Set (ι n → Bool) := {Z | ε ≤ |armCov Z (q n) (r n) true - fpCov (q n) (r n)|}
  have hsub : B ∩ creAssignmentSet (ι n) (n₁ n) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    rintro Z ⟨hZB, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, A₁, A₂, A₃] at hnot
    rcases hnot with ⟨⟨h1, h2'⟩, h3⟩
    have hc : (armSet Z true).card = n₁ n := mem_creAssignmentSet.mp hZcre
    have hge2 : (2 : ℝ) ≤ (n₁ n : ℝ) := by exact_mod_cast h2n
    have hfac_le : (n₁ n : ℝ) / ((n₁ n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hfac_pos : 0 ≤ (n₁ n : ℝ) / ((n₁ n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have hprod_lt : |armMean Z (u n) true * armMean Z (v n) true| < ε / 6 := by
      rw [abs_mul, armMean_sub_const hc (by omega), armMean_sub_const hc (by omega)]
      exact (mul_lt_mul'' h2' h3 (abs_nonneg _) (abs_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by positivity))
    have ht1 : |((n₁ n : ℝ) / ((n₁ n : ℝ) - 1)) *
        (armMean Z (fun i ↦ u n i * v n i) true - fpMean (fun i ↦ u n i * v n i))| < ε / 3 := by
      rw [abs_mul, abs_of_nonneg hfac_pos]
      exact (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)).trans_lt (by linarith)
    have ht2 : |((n₁ n : ℝ) / ((n₁ n : ℝ) - 1)) *
        (armMean Z (u n) true * armMean Z (v n) true)| < ε / 3 := by
      rw [abs_mul, abs_of_nonneg hfac_pos]
      exact (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)).trans_lt (by linarith)
    change ε ≤ |armCov Z (q n) (r n) true - fpCov (q n) (r n)| at hZB
    rw [armCov_sub_fpCov_eq_centered hc h2n hN2n (q n) (r n)] at hZB
    set X₁ := ((n₁ n : ℝ) / ((n₁ n : ℝ) - 1)) *
      (armMean Z (fun i ↦ u n i * v n i) true - fpMean (fun i ↦ u n i * v n i))
    set X₂ := ((n₁ n : ℝ) / ((n₁ n : ℝ) - 1)) * (armMean Z (u n) true * armMean Z (v n) true)
    set X₃ := ((n₁ n : ℝ) / ((n₁ n : ℝ) - 1) -
      (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1)) * fpMean (fun i ↦ u n i * v n i)
    linarith [abs_add_le (X₁ - X₂) X₃, abs_sub X₁ X₂]
  rw [show (creSubsetMeasure (ι n) (n₁ n)).real B =
      (creSubsetMeasure (ι n) (n₁ n)).real (B ∩ creAssignmentSet (ι n) (n₁ n)) by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
/-- Chebyshev consistency of the arm sample covariance under complete randomization. -/
theorem tendsto_creSubsetMeasure_armCov_sub_ge
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q r : ∀ n, ι n → ℝ) (z : Bool)
    (hn_z : Tendsto (fun n ↦ if z then n₁ n else Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hmax : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0))
    {M : ℝ} (hvar_r : ∀ᶠ n in atTop, fpVar (r n) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armCov Z (q n) (r n) z - fpCov (q n) (r n)|}) atTop (𝓝 0) := by
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte] at hn_z hmax
    exact tendsto_creCompl_congr n₁ hle (fun n Z ↦ by simp)
      (tendsto_creSubsetMeasure_armCov_sub_ge_true (fun n ↦ Fintype.card (ι n) - n₁ n) q r
        hn_z (.of_forall fun n ↦ Nat.sub_le _ _) hmax hvar_r hε)
  · simp only [↓reduceIte] at hn_z hmax
    exact tendsto_creSubsetMeasure_armCov_sub_ge_true n₁ q r hn_z hle hmax hvar_r hε
/-- Chebyshev consistency of the arm sample variance under complete randomization. -/
theorem tendsto_creSubsetMeasure_armVar_sub_ge
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q : ∀ n, ι n → ℝ) (z : Bool)
    (hn_z : Tendsto (fun n ↦ if z then n₁ n else Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hmax : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0))
    {M : ℝ} (hvar_q : ∀ᶠ n in atTop, fpVar (q n) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armVar Z (q n) z - fpVar (q n)|}) atTop (𝓝 0) := by
  simpa only [armVar_def, fpVar_def] using
    tendsto_creSubsetMeasure_armCov_sub_ge n₁ q q z hn_z hle hmax hvar_q hε
private lemma tendsto_creSubsetMeasure_armVar_div_sub_ge_true
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q : ∀ n, ι n → ℝ) (D : ℕ → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop) (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hD_pos : ∀ᶠ n in atTop, 0 < D n) (hvar_le : ∀ᶠ n in atTop, fpVar (q n) / (n₁ n : ℝ) ≤ D n)
    (hmax : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
      ((n₁ n : ℝ) ^ 2 * D n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |(armVar Z (q n) true - fpVar (q n)) / ((n₁ n : ℝ) * D n)|}) atTop (𝓝 0) := by
  let qs : ∀ n, ι n → ℝ := fun n i ↦ (1 / √((n₁ n : ℝ) * D n)) * q n i
  have h2 : ∀ᶠ n in atTop, 2 ≤ n₁ n := hn₁.eventually (eventually_ge_atTop 2)
  have hfv_eq : ∀ {n}, 0 < (n₁ n : ℝ) * D n →
      fpVar (qs n) = fpVar (q n) / ((n₁ n : ℝ) * D n) := fun {n} hpos ↦ by
    change fpVar ((1 / √((n₁ n : ℝ) * D n)) • q n) = _
    rw [fpVar_def, fpCov_smul_left, fpCov_smul_right, ← fpVar_def, ← mul_assoc, ← sq,
      one_div_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_eq_div]
  have hmax_s : Tendsto (fun n ↦ fpMaxSq (fun i ↦ qs n i - fpMean (qs n)) / (n₁ n : ℝ))
      atTop (𝓝 0) := by
    refine hmax.congr' ?_; filter_upwards [h2, hD_pos] with n h2n hDn
    have hpos : 0 < (n₁ n : ℝ) * D n := mul_pos (Nat.cast_pos.mpr (by omega)) hDn
    have hdiff : ∀ i, qs n i - fpMean (qs n) =
        (1 / √((n₁ n : ℝ) * D n)) * (q n i - fpMean (q n)) := fun i ↦ by
      change (1 / √((n₁ n : ℝ) * D n)) * q n i - fpMean ((1 / √((n₁ n : ℝ) * D n)) • q n) = _
      rw [fpMean_smul]; ring
    have hsq_eq : fpMaxSq (fun i ↦ qs n i - fpMean (qs n)) =
        fpMaxSq (fun i ↦ q n i - fpMean (q n)) / ((n₁ n : ℝ) * D n) := by
      refine le_antisymm ((fpMaxSq_le_iff (div_nonneg (fpMaxSq_nonneg _) hpos.le)).mpr fun i ↦ ?_)
        ((div_le_iff₀ hpos).mpr ((fpMaxSq_le_iff (mul_nonneg (fpMaxSq_nonneg _) hpos.le)).mpr
          fun i ↦ ?_))
      · rw [hdiff, mul_pow, one_div_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (sq_le_fpMaxSq (fun j ↦ q n j - fpMean (q n)) i) hpos.le
      · have hi := sq_le_fpMaxSq (fun j ↦ qs n j - fpMean (qs n)) i
        rwa [hdiff, mul_pow, one_div_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_eq_div,
          div_le_iff₀ hpos] at hi
    rw [hsq_eq]; field_simp
  have hvar_s : ∀ᶠ n in atTop, fpVar (qs n) ≤ 1 := by
    filter_upwards [h2, hD_pos, hvar_le] with n h2n hDn hvl
    have hn_pos : (0 : ℝ) < (n₁ n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hfv_eq (mul_pos hn_pos hDn), div_le_one (mul_pos hn_pos hDn)]
    exact (div_le_iff₀ hn_pos).mp hvl |>.trans_eq (mul_comm _ _)
  refine (tendsto_creSubsetMeasure_armVar_sub_ge n₁ qs true hn₁ hle hmax_s hvar_s hε).congr' ?_
  filter_upwards [h2, hD_pos] with n h2n hDn
  have hpos : 0 < (n₁ n : ℝ) * D n := mul_pos (Nat.cast_pos.mpr (by omega)) hDn
  have hav : ∀ Z, armVar Z (qs n) true = armVar Z (q n) true / ((n₁ n : ℝ) * D n) := fun Z ↦ by
    change armVar Z ((1 / √((n₁ n : ℝ) * D n)) • q n) true = _
    rw [armVar_def, armCov_smul_left, armCov_smul_right, ← armVar_def, ← mul_assoc, ← sq,
      one_div_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_eq_div]
  congr 1; ext Z; simp only [Set.mem_ofPred_eq, hav, hfv_eq hpos, sub_div]
/-- Ratio consistency of the conservative Neyman variance estimator under complete randomization. -/
theorem tendsto_creSubsetMeasure_neymanVarEst_div_ge
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ) (q₁ q₀ : ∀ n, ι n → ℝ)
    (hn₁ : Tendsto n₁ atTop atTop) (hn₀ : Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop)
    (hle : ∀ᶠ n in atTop, n₁ n ≤ Fintype.card (ι n))
    (hpos : ∀ᶠ n in atTop,
      0 < fpVar (q₁ n) / (n₁ n : ℝ) + fpVar (q₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))
    (hmax₁ : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q₁ n i - fpMean (q₁ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        (fpVar (q₁ n) / (n₁ n : ℝ) + fpVar (q₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))))
      atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q₀ n i - fpMean (q₀ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        (fpVar (q₁ n) / (n₁ n : ℝ) + fpVar (q₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |(armVar Z (q₁ n) true / (n₁ n : ℝ) +
            armVar Z (q₀ n) false / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) /
          (fpVar (q₁ n) / (n₁ n : ℝ) +
            fpVar (q₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) - 1|}) atTop (𝓝 0) := by
  let D : ℕ → ℝ := fun n ↦
    fpVar (q₁ n) / (n₁ n : ℝ) + fpVar (q₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
  have hD_nn : ∀ n, 0 ≤ D n := fun n ↦ add_nonneg
    (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _))
  have h1_pos : ∀ᶠ n in atTop, 0 < n₁ n := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos : ∀ᶠ n in atTop, 0 < Fintype.card (ι n) - n₁ n :=
    hn₀.eventually (eventually_ge_atTop 1)
  have hmax_of : ∀ (q : ∀ n, ι n → ℝ) (m : ℕ → ℕ),
      (∀ n, min (n₁ n) (Fintype.card (ι n) - n₁ n) ≤ m n) →
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
        (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 * D n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) / ((m n : ℝ) ^ 2 * D n))
        atTop (𝓝 0) := fun q m hm hlim ↦ by
    refine squeeze_zero' (.of_forall fun n ↦
      div_nonneg (fpMaxSq_nonneg _) (mul_nonneg (sq_nonneg _) (hD_nn n))) ?_ hlim
    filter_upwards [h1_pos, h0_pos, hpos] with n h1n h0n hDn
    exact div_le_div_of_nonneg_left (fpMaxSq_nonneg _)
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (lt_min h1n h0n))) hDn)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm n) 2)
        hDn.le)
  have hT₁ := tendsto_creSubsetMeasure_armVar_div_sub_ge_true n₁ q₁ D hn₁ hle hpos
    (.of_forall fun n ↦ le_add_of_nonneg_right (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _)))
    (hmax_of q₁ n₁ (fun n ↦ min_le_left _ _) hmax₁) (half_pos hε)
  have hT₀ : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε / 2 ≤ |(armVar Z (q₀ n) false - fpVar (q₀ n)) /
        (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) * D n)|}) atTop (𝓝 0) :=
    tendsto_creCompl_congr n₁ hle (fun n Z ↦ by simp only [armVar_creCompl, Bool.not_true])
      (tendsto_creSubsetMeasure_armVar_div_sub_ge_true (fun n ↦ Fintype.card (ι n) - n₁ n) q₀ D hn₀
        (.of_forall fun n ↦ Nat.sub_le _ _) hpos
        (.of_forall fun n ↦ le_add_of_nonneg_left (div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _)))
        (hmax_of q₀ (fun n ↦ Fintype.card (ι n) - n₁ n) (fun n ↦ min_le_right _ _) hmax₀)
        (half_pos hε))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hT₁.add hT₀)
  filter_upwards [h1_pos, h0_pos, hpos] with n h1n h0n hDn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot; simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  have hrew : (armVar Z (q₁ n) true / (n₁ n : ℝ) +
        armVar Z (q₀ n) false / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) / D n - 1 =
      (armVar Z (q₁ n) true - fpVar (q₁ n)) / ((n₁ n : ℝ) * D n) +
        (armVar Z (q₀ n) false - fpVar (q₀ n)) / (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) * D n) := by
    rw [div_sub_one hDn.ne', ← div_div, ← div_div, ← add_div]; congr 1; ring
  exact ((hrew ▸ abs_add_le _ _).trans_lt (by linarith [hnot.1, hnot.2])).not_ge hZ
end ChebyshevConsistency

/-! ### 5. Varying-Space Portmanteau Conditioning Transfer -/

/-- Preservation of `o_p(1)` probability limits under conditioning on events `A i` whose
probabilities converge to a strictly positive limit `p_a > 0`. -/
theorem tendsto_cond_measureReal_of_tendsto_zero {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsFiniteMeasure (P i)]
    (A B : (i : ι) → Set (Ω i)) (hA : ∀ i, MeasurableSet (A i)) {p_a : ℝ} (hp_a : 0 < p_a)
    (hPA : Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 p_a))
    (hPB : Tendsto (fun i ↦ (P i).real (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ((P i)[|A i]).real (B i)) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa [zero_div] using Filter.Tendsto.div hPB hPA hp_a.ne')
  filter_upwards [(tendsto_order.1 hPA).1 0 hp_a] with i hAi_pos
  rw [Measure.real, cond_apply (hA i), ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) hAi_pos.le
private lemma map_cond_apply_real {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω}
    {X : Ω → E} {W : Ω → F} (hXW : AEMeasurable (fun ω ↦ (X ω, W ω)) P)
    {A : Set F} (hA : MeasurableSet A) {S : Set E} (hS : MeasurableSet S) :
    ((P[|W ⁻¹' A]).map X).real S = (P.map (fun ω ↦ (X ω, W ω))).real (S ×ˢ A) /
      (P.map (fun ω ↦ (X ω, W ω))).real (Set.univ ×ˢ A) := by
  have hX_cond : AEMeasurable X (P[|W ⁻¹' A]) :=
    (measurable_fst.comp_aemeasurable hXW).mono_ac cond_absolutelyContinuous
  have hpreA : NullMeasurableSet (W ⁻¹' A) P :=
    (measurable_snd.comp_aemeasurable hXW).nullMeasurableSet_preimage hA
  rw [Measure.real, Measure.map_apply_of_aemeasurable hX_cond hS, cond, smul_apply,
    Measure.restrict_apply₀' hpreA, Set.inter_comm, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hXW (hS.prod hA),
    Measure.map_apply_of_aemeasurable hXW (MeasurableSet.univ.prod hA),
    show (fun ω ↦ (X ω, W ω)) ⁻¹' (S ×ˢ A) = W ⁻¹' A ∩ X ⁻¹' S by ext ω; simp [and_comm],
    show (fun ω ↦ (X ω, W ω)) ⁻¹' (Set.univ ×ˢ A) = W ⁻¹' A by ext ω; simp]
/-- Portmanteau conditioning theorem (eventual-equality version) across varying probability spaces:
if `(X i, W i) → (Z, V)` in distribution along a countably generated filter `l`, `A` is a Borel
continuity set of `V` with `P'.real (V ⁻¹' A) > 0`, and probability measures `μ i` eventually agree
with `(P i)[|W i ⁻¹' A]`, then `X i → Z` in distribution under `(μ, P'[|V ⁻¹' A])`. -/
theorem tendstoInDistribution_cond_of_tendstoInDistribution_prod_eventually
    {ι E F Ω' : Type*} {Ω : ι → Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {X : (i : ι) → Ω i → E} {W : (i : ι) → Ω i → F} {Z : Ω' → E} {V : Ω' → F}
    {P μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (μ i)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hjoint : TendstoInDistribution (fun i ω ↦ (X i ω, W i ω)) l (fun ω' ↦ (Z ω', V ω')) P P')
    {A : Set F} (hA : MeasurableSet A) (hA_pos : 0 < P'.real (V ⁻¹' A))
    (hA_frontier : P' (V ⁻¹' frontier A) = 0) (hX_μ : ∀ i, AEMeasurable (X i) (μ i))
    (hμ_eq : ∀ᶠ i in l, μ i = (P i)[|W i ⁻¹' A]) :
    have : IsProbabilityMeasure (P'[|V ⁻¹' A]) :=
      cond_isProbabilityMeasure (by intro h0; simp [Measure.real, h0] at hA_pos)
    TendstoInDistribution X l Z μ (P'[|V ⁻¹' A]) := by
  have : IsProbabilityMeasure (P'[|V ⁻¹' A]) :=
    cond_isProbabilityMeasure (by intro h0; simp [Measure.real, h0] at hA_pos)
  refine ⟨hX_μ, (measurable_fst.comp_aemeasurable hjoint.aemeasurable_limit).mono_ac
    cond_absolutelyContinuous, ?_⟩
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  let ν : ι → ProbabilityMeasure (E × F) := fun i ↦ ⟨(P i).map (fun ω ↦ (X i ω, W i ω)),
    (Measure.isProbabilityMeasure_map_iff (hjoint.forall_aemeasurable i)).mpr inferInstance⟩
  let ν' : ProbabilityMeasure (E × F) := ⟨P'.map (fun ω' ↦ (Z ω', V ω')),
    (Measure.isProbabilityMeasure_map_iff hjoint.aemeasurable_limit).mpr inferInstance⟩
  have hfront_eq : frontier (Set.univ ×ˢ A : Set (E × F)) = Set.univ ×ˢ frontier A := by
    rw [frontier_prod_eq, closure_univ, frontier_univ, empty_prod, Set.union_empty]
  have hfrontier_univA : (ν' : Measure (E × F)) (frontier (Set.univ ×ˢ A)) = 0 := by
    rw [hfront_eq]; dsimp [ν']
    rw [Measure.map_apply_of_aemeasurable hjoint.aemeasurable_limit
      (MeasurableSet.univ.prod isClosed_frontier.measurableSet),
      show (fun ω' ↦ (Z ω', V ω')) ⁻¹' (Set.univ ×ˢ frontier A) = V ⁻¹' frontier A by ext ω'; simp,
      hA_frontier]
  have hden_tendsto : Tendsto (fun i ↦ (ν i : Measure (E × F)).real (Set.univ ×ˢ A)) l
      (𝓝 ((ν' : Measure (E × F)).real (Set.univ ×ˢ A))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hjoint.tendsto
        hfrontier_univA)
  have hden_pos : 0 < (ν' : Measure (E × F)).real (Set.univ ×ˢ A) := by
    dsimp [ν']; rwa [Measure.real, Measure.map_apply_of_aemeasurable hjoint.aemeasurable_limit
      (MeasurableSet.univ.prod hA),
      show (fun ω' ↦ (Z ω', V ω')) ⁻¹' (Set.univ ×ˢ A) = V ⁻¹' A by ext ω'; simp, ← Measure.real]
  refine tendsto_of_forall_isClosed_limsup_real_le' fun C hC ↦ ?_
  have hlim_sub : ∀ᶠ i in l, ((μ i).map (X i)).real C =
      (ν i : Measure (E × F)).real (C ×ˢ A) / (ν i : Measure (E × F)).real (Set.univ ×ˢ A) :=
    hμ_eq.mono fun i hi ↦ hi ▸ map_cond_apply_real (hjoint.forall_aemeasurable i) hA
      hC.measurableSet
  have hrhs_eq : ((P'[|V ⁻¹' A]).map Z).real C =
      (ν' : Measure (E × F)).real (C ×ˢ A) / (ν' : Measure (E × F)).real (Set.univ ×ˢ A) :=
    map_cond_apply_real hjoint.aemeasurable_limit hA hC.measurableSet
  have hlimsup_CA : l.limsup (fun i ↦ (ν i : Measure (E × F)).real (C ×ˢ closure A)) ≤
      (ν' : Measure (E × F)).real (C ×ˢ A) := by
    have hsub : C ×ˢ closure A ⊆ C ×ˢ A ∪ Set.univ ×ˢ frontier A := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [closure_eq_self_union_frontier] at hy
      exact hy.elim (fun hyA ↦ Or.inl ⟨hx, hyA⟩) (fun hyF ↦ Or.inr ⟨trivial, hyF⟩)
    have hzero : (ν' : Measure (E × F)).real (Set.univ ×ˢ frontier A) = 0 := by
      rw [Measure.real, ← hfront_eq, hfrontier_univA, ENNReal.toReal_zero]
    calc l.limsup (fun i ↦ (ν i : Measure (E × F)).real (C ×ˢ closure A))
        = (l.limsup (fun i ↦ (ν i : Measure (E × F)) (C ×ˢ closure A))).toReal :=
          ENNReal.limsup_toReal_eq ENNReal.one_ne_top
            (.of_forall fun i ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      _ ≤ (ν' : Measure (E × F)).real (C ×ˢ closure A) :=
          ENNReal.toReal_mono (measure_ne_top _ _)
            (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hjoint.tendsto
              (hC.prod isClosed_closure))
      _ ≤ (ν' : Measure (E × F)).real (C ×ˢ A) := (measureReal_mono hsub).trans
          ((measureReal_union_le _ _).trans (by rw [hzero, add_zero]))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := (ν' : Measure (E × F)).real (Set.univ ×ˢ A)
  have hnum_lt := hlimsup_CA.trans_lt (show (ν' : Measure (E × F)).real (C ×ˢ A) <
    (ν' : Measure (E × F)).real (C ×ˢ A) + ε * δ / 2 by linarith [mul_pos hε hden_pos])
  have hbdd_CA : IsBoundedUnder (· ≤ ·) l
      (fun i ↦ (ν i : Measure (E × F)).real (C ×ˢ closure A)) :=
    isBoundedUnder_of ⟨1, fun i ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])⟩
  have hquot_lim : Tendsto (fun i ↦ ((ν' : Measure (E × F)).real (C ×ˢ A) + ε * δ / 2) /
      (ν i : Measure (E × F)).real (Set.univ ×ˢ A)) l
      (𝓝 (((ν' : Measure (E × F)).real (C ×ˢ A) + ε * δ / 2) / δ)) :=
    tendsto_const_nhds.div hden_tendsto hden_pos.ne'
  have htarget_lt : ((ν' : Measure (E × F)).real (C ×ˢ A) + ε * δ / 2) / δ <
      (ν' : Measure (E × F)).real (C ×ˢ A) / δ + ε := by
    have hδ_ne : δ ≠ 0 := hden_pos.ne'
    have : ((ν' : Measure (E × F)).real (C ×ˢ A) + ε * δ / 2) / δ =
        (ν' : Measure (E × F)).real (C ×ˢ A) / δ + ε / 2 := by field_simp
    linarith
  refine limsup_le_of_le (isCoboundedUnder_le_of_le l (x := 0) fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hlim_sub, eventually_lt_of_limsup_lt hnum_lt hbdd_CA,
    (tendsto_order.1 hquot_lim).2 _ htarget_lt,
    (tendsto_order.1 hden_tendsto).1 0 hden_pos] with i hi hnum hq hdp
  change ((μ i).map (X i)).real C ≤ ((P'[|V ⁻¹' A]).map Z).real C + ε; rw [hi, hrhs_eq]
  exact (div_le_div_of_nonneg_right
    ((measureReal_mono (Set.prod_mono_right subset_closure)).trans hnum.le) hdp.le).trans hq.le
/-- Portmanteau conditioning theorem across varying probability spaces when every conditional
measure `(P i)[|W i ⁻¹' A]` has positive conditioning mass. -/
theorem tendstoInDistribution_cond_of_tendstoInDistribution_prod
    {ι E F Ω' : Type*} {Ω : ι → Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {X : (i : ι) → Ω i → E} {W : (i : ι) → Ω i → F} {Z : Ω' → E} {V : Ω' → F}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hjoint : TendstoInDistribution (fun i ω ↦ (X i ω, W i ω)) l (fun ω' ↦ (Z ω', V ω')) P P')
    {A : Set F} (hA : MeasurableSet A) (hA_pos : 0 < P'.real (V ⁻¹' A))
    (hA_frontier : P' (V ⁻¹' frontier A) = 0) (hpos : ∀ i, P i (W i ⁻¹' A) ≠ 0) :
    have : ∀ i, IsProbabilityMeasure ((P i)[|W i ⁻¹' A]) :=
      fun i ↦ cond_isProbabilityMeasure (hpos i)
    have : IsProbabilityMeasure (P'[|V ⁻¹' A]) :=
      cond_isProbabilityMeasure (by intro h0; simp [Measure.real, h0] at hA_pos)
    TendstoInDistribution X l Z (fun i ↦ (P i)[|W i ⁻¹' A]) (P'[|V ⁻¹' A]) := by
  have : ∀ i, IsProbabilityMeasure ((P i)[|W i ⁻¹' A]) :=
    fun i ↦ cond_isProbabilityMeasure (hpos i)
  have : IsProbabilityMeasure (P'[|V ⁻¹' A]) :=
    cond_isProbabilityMeasure (by intro h0; simp [Measure.real, h0] at hA_pos)
  exact tendstoInDistribution_cond_of_tendstoInDistribution_prod_eventually hjoint hA hA_pos
    hA_frontier (fun i ↦ (measurable_fst.comp_aemeasurable (hjoint.forall_aemeasurable i)).mono_ac
      cond_absolutelyContinuous) (.of_forall fun _ ↦ rfl)

end ProbabilityTheory
