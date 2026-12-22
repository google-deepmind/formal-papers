module

public import PaperLib.LinearAlgebra.Matrix.BangSign
public import Mathlib.Data.Int.Log
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.Combinatorics.Polytope.CubeCover.BangEscape

/-!
# Non-Centered Hoeffding Inequality, Base-10 Magnitude Spread, and Biased Cube Anti-Concentration

This module develops reusable probabilistic and combinatorial tools relating base-10 coordinate
magnitudes to anti-concentration on biased $\{\pm 1\}$ Boolean cubes:

1. **Non-centered Hoeffding's inequality (`ProbabilityTheory.iIndepFun`)**:
   two-sided tail bounds for finite sums of mutually independent bounded real random variables
   around their expectation, deduced from
   `PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc`
   by centering each summand at its Bochner integral.
2. **Base-10 magnitude and distinct-magnitude count (`Real`)**:
   the predicate `Real.HasMagnitude`, unique existence on $\mathbb{R} \setminus \{0\}$, the
   integer-valued magnitude function `Real.magnitude` (`0` at `0`, else the unique `m` with
   $10^m \le |x| < 10^{m+1}$), the $10$-factor separation lemma for magnitudes differing by at
   least $2$, and the finite distinct-magnitude set `Real.magnitudeSet`.
3. **Biased $\{\pm 1\}$ cube measure and many-magnitudes anti-concentration (`ProbabilityTheory`)**:
   the product Bernoulli measure `ProbabilityTheory.biasedSignCubeMeasure` on
   $\iota \to \mathrm{Bool}$, its singleton/finset/set probability formulas, coordinate independence
   and expectations for `Matrix.bangSignVec`, the super-increasing uniqueness lemma on same-parity
   distinct magnitudes, and exponential anti-concentration for linear forms in `Matrix.bangSignVec`
   when $|\mathrm{magnitudeSet}(v)| \ge S$.
4. **Non-vacuity and sharpness witnesses**:
   explicit finite-dimensional positive witness on `Fin 2`, together with sharpness witnesses
   showing that dropping the bias interval `[1 / 3, 2 / 3]` or replacing distinct-magnitude count
   by nonzero support size falsifies the bound `(2 / 3) ^ ((S + 1) / 2)`.

## Main declarations

- `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_mem_Icc`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc`:
  non-centered two-sided Hoeffding inequalities.
- `Real.HasMagnitude`, `Real.hasMagnitude_def`, `Real.hasMagnitude_iff`,
  `Real.existsUnique_hasMagnitude_of_ne_zero`, `Real.magnitude`, `Real.magnitude_def`,
  `Real.magnitude_zero`, `Real.magnitude_spec`, `Real.hasMagnitude_iff_eq_magnitude`,
  `Real.magnitude_neg`, `Real.magnitude_abs`, `Real.magnitude_ten_zpow`,
  `Real.abs_gt_ten_mul_abs_of_magnitude_sub_ge_two`: base-10 magnitude predicate and function.
- `Real.magnitudeSet`, `Real.magnitudeSet_def`, `Real.mem_magnitudeSet_iff`,
  `Real.magnitudeSet_mono`, `Real.card_magnitudeSet_mono`,
  `Real.card_magnitudeSet_le_card_filter`, `Real.card_magnitudeSet_ge_iff`: finite set of
  distinct magnitudes of nonzero entries of a vector.
- `ProbabilityTheory.biasedSignCubeMeasure`, `ProbabilityTheory.biasedSignCubeMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureBiasedSignCubeMeasure`,
  `ProbabilityTheory.biasedSignCubeMeasure_singleton`,
  `ProbabilityTheory.biasedSignCubeMeasure_real_singleton`,
  `ProbabilityTheory.biasedSignCubeMeasure_finset`,
  `ProbabilityTheory.biasedSignCubeMeasure_real_finset`,
  `ProbabilityTheory.biasedSignCubeMeasure_apply`,
  `ProbabilityTheory.biasedSignCubeMeasure_real_apply`,
  `ProbabilityTheory.iIndepFun_eval_biasedSignCubeMeasure`,
  `ProbabilityTheory.iIndepFun_bangSignVec_biasedSignCubeMeasure`,
  `ProbabilityTheory.integrable_bangSignVec_biasedSignCubeMeasure`,
  `ProbabilityTheory.integral_bangSignVec_biasedSignCubeMeasure`: biased $\{\pm 1\}$ cube
  measure API.
- `ProbabilityTheory.eq_of_dotProduct_bangSignVec_eq`,
  `ProbabilityTheory.measureReal_dotProduct_bangSignVec_eq_le_of_card_magnitudeSet`,
  `ProbabilityTheory.measureReal_dotProduct_bangSignVec_eq_le_of_mem_Icc`: uniqueness on
  same-parity distinct magnitudes and exponential anti-concentration.
- `ProbabilityTheory.biasedSignCube_fin2_witness`,
  `ProbabilityTheory.biasedSignCube_not_mem_Icc_sharpness_witness`,
  `ProbabilityTheory.biasedSignCube_support_not_magnitude_sharpness_witness`: non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

namespace ProbabilityTheory.iIndepFun

open MeasureTheory

section NonCenteredHoeffding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Non-centered Hoeffding's inequality** (two-sided tail): for mutually independent random
variables `Z j` (`j ∈ s`) almost surely taking values in `[a j, b j]` on a probability space `P`,
and any `t ≥ 0`:
`P.real {ω | t ≤ |∑ j ∈ s, Z j ω - ∫ ω', (∑ j ∈ s, Z j ω') ∂P|} ≤`
`2 * Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2)`. -/
theorem measureReal_abs_sum_sub_integral_ge_le_of_mem_Icc {ι : Type*} {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z P) {s : Finset ι} {a b : ι → ℝ}
    (hmeas : ∀ j ∈ s, AEMeasurable (Z j) P)
    (hbdd : ∀ j ∈ s, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j ∈ s, Z j ω - ∫ ω', (∑ j ∈ s, Z j ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Z' : ι → Ω → ℝ := fun j ω ↦ Z j ω - ∫ ω', Z j ω' ∂P
  let a' : ι → ℝ := fun j ↦ a j - ∫ ω', Z j ω' ∂P
  let b' : ι → ℝ := fun j ↦ b j - ∫ ω', Z j ω' ∂P
  have hint : ∀ j ∈ s, Integrable (Z j) P := fun j hj ↦
    Integrable.of_mem_Icc (a j) (b j) (hmeas j hj) (hbdd j hj)
  have hindep' : iIndepFun Z' P :=
    h_indep.comp (fun j x ↦ x - ∫ ω', Z j ω' ∂P) fun j ↦ measurable_id.sub_const _
  have hmeas' : ∀ j ∈ s, AEMeasurable (Z' j) P := fun j hj ↦ (hmeas j hj).sub_const _
  have hmean' : ∀ j ∈ s, ∫ ω, Z' j ω ∂P = 0 := fun j hj ↦ by
    simp only [Z']
    rw [integral_sub (hint j hj) (integrable_const _), integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hbdd' : ∀ j ∈ s, ∀ᵐ ω ∂P, Z' j ω ∈ Set.Icc (a' j) (b' j) := fun j hj ↦ by
    filter_upwards [hbdd j hj] with ω ⟨ha, hb⟩
    exact ⟨sub_le_sub_right ha _, sub_le_sub_right hb _⟩
  have hhoef :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc
      hindep' hmeas' hmean' hbdd' ht
  have hint_sum : ∫ ω', (∑ j ∈ s, Z j ω') ∂P = ∑ j ∈ s, ∫ ω', Z j ω' ∂P :=
    integral_finsetSum s hint
  have hset : {ω | t ≤ |∑ j ∈ s, Z j ω - ∫ ω', (∑ j ∈ s, Z j ω') ∂P|} =
      {ω | t ≤ |∑ j ∈ s, Z' j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z', Finset.sum_sub_distrib, hint_sum]
  have hdenom : ∑ j ∈ s, (b' j - a' j) ^ 2 = ∑ j ∈ s, (b j - a j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [a', b']; ring
  rw [hdenom] at hhoef
  rwa [hset]

/-- **Non-centered Hoeffding's inequality** (`Fintype` two-sided tail over `Finset.univ`). -/
theorem measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc {ι : Type*} [Fintype ι]
    {Z : ι → Ω → ℝ} (h_indep : iIndepFun Z P) {a b : ι → ℝ}
    (hmeas : ∀ j : ι, AEMeasurable (Z j) P)
    (hbdd : ∀ j : ι, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j : ι, Z j ω - ∫ ω', (∑ j : ι, Z j ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) :=
  measureReal_abs_sum_sub_integral_ge_le_of_mem_Icc h_indep (fun j _ ↦ hmeas j)
    (fun j _ ↦ hbdd j) ht

end NonCenteredHoeffding

end ProbabilityTheory.iIndepFun

namespace Real

/-! ### Base-10 Magnitude and Distinct-Magnitude Set -/

section Magnitude

/-- Predicate stating that `x : ℝ` has base-10 magnitude `m : ℤ`, i.e.
`(10 : ℝ) ^ m ≤ |x| ∧ |x| < (10 : ℝ) ^ (m + 1)`. -/
def HasMagnitude (x : ℝ) (m : ℤ) : Prop :=
  (10 : ℝ) ^ m ≤ |x| ∧ |x| < (10 : ℝ) ^ (m + 1)

/-- Definitional unfolding of `Real.HasMagnitude`. -/
lemma hasMagnitude_def (x : ℝ) (m : ℤ) :
    HasMagnitude x m = ((10 : ℝ) ^ m ≤ |x| ∧ |x| < (10 : ℝ) ^ (m + 1)) := rfl

/-- Characterization of `Real.HasMagnitude`. -/
@[simp, grind =]
lemma hasMagnitude_iff (x : ℝ) (m : ℤ) :
    HasMagnitude x m ↔ (10 : ℝ) ^ m ≤ |x| ∧ |x| < (10 : ℝ) ^ (m + 1) := Iff.rfl

/-- Every nonzero real number has a unique base-10 magnitude `m : ℤ`. -/
theorem existsUnique_hasMagnitude_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ∃! m : ℤ, HasMagnitude x m := by
  refine ⟨Int.log 10 |x|, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact_mod_cast Int.zpow_log_le_self (R := ℝ) (b := 10) (by decide) (abs_pos.mpr hx)
    · exact_mod_cast Int.lt_zpow_succ_log_self (R := ℝ) (b := 10) (by decide) |x|
  · intro m hm
    have h1 : (10 : ℝ) ^ m < (10 : ℝ) ^ (Int.log 10 |x| + 1) :=
      lt_of_le_of_lt hm.1
        (by exact_mod_cast Int.lt_zpow_succ_log_self (R := ℝ) (b := 10) (by decide) |x|)
    have h2 : (10 : ℝ) ^ Int.log 10 |x| < (10 : ℝ) ^ (m + 1) :=
      lt_of_le_of_lt
        (by exact_mod_cast Int.zpow_log_le_self (R := ℝ) (b := 10) (by decide) (abs_pos.mpr hx))
        hm.2
    rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 10)] at h1 h2
    omega

/-- The base-10 magnitude of `x : ℝ`, equal to `0` when `x = 0` and the unique `m : ℤ`
with `10 ^ m ≤ |x| < 10 ^ (m + 1)` when `x ≠ 0`. -/
noncomputable def magnitude (x : ℝ) : ℤ :=
  Int.log 10 |x|

/-- Definitional unfolding of `Real.magnitude`. -/
lemma magnitude_def (x : ℝ) : magnitude x = Int.log 10 |x| := rfl

/-- The magnitude of `0` is `0`. -/
@[simp, grind =]
theorem magnitude_zero : magnitude 0 = 0 := by
  simp [magnitude_def]

/-- For every nonzero `x : ℝ`, `Real.magnitude x` satisfies `Real.HasMagnitude x (magnitude x)`. -/
theorem magnitude_spec {x : ℝ} (hx : x ≠ 0) : HasMagnitude x (magnitude x) := by
  rw [hasMagnitude_iff, magnitude_def]
  refine ⟨?_, ?_⟩
  · exact_mod_cast Int.zpow_log_le_self (R := ℝ) (b := 10) (by decide) (abs_pos.mpr hx)
  · exact_mod_cast Int.lt_zpow_succ_log_self (R := ℝ) (b := 10) (by decide) |x|

/-- For nonzero `x : ℝ`, `HasMagnitude x m` holds if and only if `m = magnitude x`. -/
theorem hasMagnitude_iff_eq_magnitude {x : ℝ} (hx : x ≠ 0) (m : ℤ) :
    HasMagnitude x m ↔ m = magnitude x := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ magnitude_spec hx⟩
  obtain ⟨m₀, -, huniq⟩ := existsUnique_hasMagnitude_of_ne_zero hx
  exact (huniq m hm).trans (huniq (magnitude x) (magnitude_spec hx)).symm

/-- Negation preserves `Real.magnitude`. -/
@[simp, grind =]
theorem magnitude_neg (x : ℝ) : magnitude (-x) = magnitude x := by
  simp [magnitude_def]

/-- Absolute value preserves `Real.magnitude`. -/
@[simp, grind =]
theorem magnitude_abs (x : ℝ) : magnitude |x| = magnitude x := by
  simp [magnitude_def]

/-- Base-10 powers have magnitude equal to their exponent. -/
@[simp, grind =]
theorem magnitude_ten_zpow (m : ℤ) : magnitude ((10 : ℝ) ^ m) = m := by
  have hne : (10 : ℝ) ^ m ≠ 0 := by positivity
  refine ((hasMagnitude_iff_eq_magnitude hne m).mp ?_).symm
  rw [hasMagnitude_iff, abs_of_pos (by positivity)]
  exact ⟨le_rfl, zpow_lt_zpow_right₀ (by norm_num) (lt_add_one m)⟩

/-- If `x ≠ 0`, `y ≠ 0`, and `magnitude y + 2 ≤ magnitude x`, then `10 * |y| < |x|`. -/
theorem abs_gt_ten_mul_abs_of_magnitude_sub_ge_two {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : magnitude y + 2 ≤ magnitude x) :
    10 * |y| < |x| := by
  have hy_lt : |y| < (10 : ℝ) ^ (magnitude y + 1) := (magnitude_spec hy).2
  have hx_ge : (10 : ℝ) ^ magnitude x ≤ |x| := (magnitude_spec hx).1
  have hpow : (10 : ℝ) * (10 : ℝ) ^ (magnitude y + 1) = (10 : ℝ) ^ (magnitude y + 2) := by
    rw [show (10 : ℝ) * (10 : ℝ) ^ (magnitude y + 1) =
        (10 : ℝ) ^ (1 : ℤ) * (10 : ℝ) ^ (magnitude y + 1) by simp,
      ← zpow_add₀ (by norm_num)]
    ring_nf
  calc
    10 * |y| < 10 * (10 : ℝ) ^ (magnitude y + 1) := by gcongr
    _ = (10 : ℝ) ^ (magnitude y + 2) := hpow
    _ ≤ (10 : ℝ) ^ magnitude x := zpow_le_zpow_right₀ (by norm_num) h
    _ ≤ |x| := hx_ge

end Magnitude

section MagnitudeSet

/-- The finite set of distinct base-10 magnitudes of the nonzero entries of `v : ι → ℝ` over
`s : Finset ι`. -/
noncomputable def magnitudeSet {ι : Type*} (v : ι → ℝ) (s : Finset ι) : Finset ℤ :=
  by classical exact (s.filter (fun j ↦ v j ≠ 0)).image (fun j ↦ magnitude (v j))

/-- Definitional unfolding of `Real.magnitudeSet`. -/
lemma magnitudeSet_def {ι : Type*} (v : ι → ℝ) (s : Finset ι) :
    magnitudeSet v s =
      by classical exact (s.filter (fun j ↦ v j ≠ 0)).image (fun j ↦ magnitude (v j)) := rfl

/-- Membership characterization for `Real.magnitudeSet`. -/
@[simp, grind =]
lemma mem_magnitudeSet_iff {ι : Type*} {v : ι → ℝ} {s : Finset ι} {m : ℤ} :
    m ∈ magnitudeSet v s ↔ ∃ j ∈ s, v j ≠ 0 ∧ magnitude (v j) = m := by
  classical
  simp [magnitudeSet_def, and_assoc]

/-- `Real.magnitudeSet` is monotone in the index subset `s`. -/
theorem magnitudeSet_mono {ι : Type*} (v : ι → ℝ) {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) :
    magnitudeSet v s₁ ⊆ magnitudeSet v s₂ := by
  intro m hm
  rcases mem_magnitudeSet_iff.mp hm with ⟨j, hj, hvj, rfl⟩
  exact mem_magnitudeSet_iff.mpr ⟨j, h hj, hvj, rfl⟩

/-- The cardinality of `Real.magnitudeSet` is monotone in `s`. -/
theorem card_magnitudeSet_mono {ι : Type*} (v : ι → ℝ) {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) :
    (magnitudeSet v s₁).card ≤ (magnitudeSet v s₂).card :=
  Finset.card_le_card (magnitudeSet_mono v h)

/-- The number of distinct magnitudes on `s` is at most the number of nonzero entries on `s`. -/
theorem card_magnitudeSet_le_card_filter {ι : Type*} (v : ι → ℝ) (s : Finset ι) :
    (magnitudeSet v s).card ≤ (by classical exact (s.filter (fun j ↦ v j ≠ 0)).card) := by
  classical
  rw [magnitudeSet_def]
  exact Finset.card_image_le

/-- `v` has at least `S` distinct magnitudes on `s` if and only if there exists a subset `t ⊆ s`
of size `S` on which `v` is nonzero and `j ↦ magnitude (v j)` is injective. -/
theorem card_magnitudeSet_ge_iff {ι : Type*} (v : ι → ℝ) (s : Finset ι) (S : ℕ) :
    S ≤ (magnitudeSet v s).card ↔
      ∃ t ⊆ s, t.card = S ∧ (∀ j ∈ t, v j ≠ 0) ∧ Set.InjOn (fun j ↦ magnitude (v j)) t := by
  classical
  constructor
  · intro hS
    obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hS
    let pick : {m : ℤ // m ∈ M'} → ι := fun m ↦ (mem_magnitudeSet_iff.mp (hM'sub m.property)).choose
    have hpick_spec : ∀ m : {m : ℤ // m ∈ M'},
        pick m ∈ s ∧ v (pick m) ≠ 0 ∧ magnitude (v (pick m)) = m.val := fun m ↦
      (mem_magnitudeSet_iff.mp (hM'sub m.property)).choose_spec
    have hpick_inj : Function.Injective pick := by
      intro m₁ m₂ heq
      ext
      rw [← (hpick_spec m₁).2.2, ← (hpick_spec m₂).2.2, heq]
    let t : Finset ι := M'.attach.image pick
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, -, rfl⟩
      exact (hpick_spec m).1
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach, hM'card]
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, -, rfl⟩
      exact (hpick_spec m).2.1
    · intro j₁ hj₁ j₂ hj₂ heq
      rcases Finset.mem_image.mp hj₁ with ⟨m₁, -, rfl⟩
      rcases Finset.mem_image.mp hj₂ with ⟨m₂, -, rfl⟩
      have hm : m₁ = m₂ := Subtype.ext (by
        dsimp only at heq
        rw [← (hpick_spec m₁).2.2, ← (hpick_spec m₂).2.2, heq])
      rw [hm]
  · rintro ⟨t, hts, rfl, hne, hinj⟩
    have himg : t.image (fun j ↦ magnitude (v j)) ⊆ magnitudeSet v s := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact mem_magnitudeSet_iff.mpr ⟨j, hts hj, hne j hj, rfl⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg

end MagnitudeSet

end Real

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal Finset unitInterval

/-! ### Biased $\{\pm 1\}$ Cube Measure -/

section BiasedSignCube

/-- The biased product probability measure on `ι → Bool` whose `j`-th coordinate equals `true`
with probability `p j : unitInterval` and `false` with probability `1 - p j`. -/
noncomputable def biasedSignCubeMeasure (ι : Type*) [Fintype ι]
    (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.pi fun j : ι ↦ bernoulliMeasure true false (p j)

/-- Definitional unfolding of `ProbabilityTheory.biasedSignCubeMeasure`. -/
theorem biasedSignCubeMeasure_def (ι : Type*) [Fintype ι] (p : ι → unitInterval) :
    biasedSignCubeMeasure ι p = Measure.pi fun j : ι ↦ bernoulliMeasure true false (p j) :=
  rfl

/-- `ProbabilityTheory.biasedSignCubeMeasure ι p` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureBiasedSignCubeMeasure (ι : Type*) [Fintype ι]
    (p : ι → unitInterval) :
    IsProbabilityMeasure (biasedSignCubeMeasure ι p) := by
  rw [biasedSignCubeMeasure_def]
  infer_instance

/-- Every configuration `x : ι → Bool` has `ℝ≥0∞`-mass equal to the product of coordinate
probabilities under `biasedSignCubeMeasure ι p`. -/
@[simp, grind =]
theorem biasedSignCubeMeasure_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (x : ι → Bool) :
    biasedSignCubeMeasure ι p {x} =
      ∏ j : ι, if x j then (unitInterval.toNNReal (p j) : ℝ≥0∞)
        else (unitInterval.toNNReal (σ (p j)) : ℝ≥0∞) := by
  rw [biasedSignCubeMeasure_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hxj : x j
  · simp
  · simp

/-- Every configuration `x : ι → Bool` has real probability
`∏ j : ι, if x j then (p j : ℝ) else 1 - (p j : ℝ)` under `biasedSignCubeMeasure ι p`. -/
@[simp, grind =]
theorem biasedSignCubeMeasure_real_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (x : ι → Bool) :
    (biasedSignCubeMeasure ι p).real {x} =
      ∏ j : ι, if x j then (p j : ℝ) else 1 - (p j : ℝ) := by
  simp only [measureReal_def, biasedSignCubeMeasure_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases x j <;> simp

/-- The `ℝ≥0∞`-mass of a finite set `S : Finset (ι → Bool)` under
`biasedSignCubeMeasure ι p`. -/
theorem biasedSignCubeMeasure_finset {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (S : Finset (ι → Bool)) :
    biasedSignCubeMeasure ι p (S : Set (ι → Bool)) =
      ∑ x ∈ S, ∏ j : ι, if x j then (unitInterval.toNNReal (p j) : ℝ≥0∞)
        else (unitInterval.toNNReal (σ (p j)) : ℝ≥0∞) := by
  have hsum : (S : Set (ι → Bool)) = ⋃ x ∈ S, ({x} : Set (ι → Bool)) := by
    ext x
    simp
  rw [hsum, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy]) (fun _ _ ↦ .of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ biasedSignCubeMeasure_singleton p x

/-- The real probability of a finite set `S : Finset (ι → Bool)` under
`biasedSignCubeMeasure ι p`. -/
theorem biasedSignCubeMeasure_real_finset {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (S : Finset (ι → Bool)) :
    (biasedSignCubeMeasure ι p).real (S : Set (ι → Bool)) =
      ∑ x ∈ S, ∏ j : ι, if x j then (p j : ℝ) else 1 - (p j : ℝ) := by
  rw [measureReal_def, biasedSignCubeMeasure_finset]
  rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.prod_ne_top fun j _ ↦ by
    cases x j <;> simp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases x j <;> simp

/-- The `ℝ≥0∞`-mass of any subset `S : Set (ι → Bool)` under `biasedSignCubeMeasure ι p`. -/
theorem biasedSignCubeMeasure_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (S : Set (ι → Bool)) :
    biasedSignCubeMeasure ι p S =
      ∑ x : ι → Bool, S.indicator (fun y ↦ ∏ j : ι, if y j then (unitInterval.toNNReal (p j) : ℝ≥0∞)
        else (unitInterval.toNNReal (σ (p j)) : ℝ≥0∞)) x := by
  classical
  have hfin : S.Finite := Set.toFinite S
  conv_lhs => rw [← hfin.coe_toFinset, biasedSignCubeMeasure_finset]
  rw [← Finset.sum_indicator_subset _ (Finset.subset_univ hfin.toFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- The real probability of any subset `S : Set (ι → Bool)` under `biasedSignCubeMeasure ι p`. -/
theorem biasedSignCubeMeasure_real_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (S : Set (ι → Bool)) :
    (biasedSignCubeMeasure ι p).real S =
      ∑ x : ι → Bool,
        S.indicator (fun y ↦ ∏ j : ι, if y j then (p j : ℝ) else 1 - (p j : ℝ)) x := by
  classical
  have hfin : S.Finite := Set.toFinite S
  conv_lhs => rw [← hfin.coe_toFinset, biasedSignCubeMeasure_real_finset]
  rw [← Finset.sum_indicator_subset _ (Finset.subset_univ hfin.toFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- The coordinate projections `x ↦ x j` on `ι → Bool` are mutually independent under
`biasedSignCubeMeasure ι p`. -/
theorem iIndepFun_eval_biasedSignCubeMeasure (ι : Type*) [Fintype ι] (p : ι → unitInterval) :
    iIndepFun (fun (j : ι) (x : ι → Bool) ↦ x j) (biasedSignCubeMeasure ι p) := by
  rw [biasedSignCubeMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- The `Matrix.bangSignVec` coordinate random variables `x ↦ (Matrix.bangSignVec x j : ℝ)` are
mutually independent under `biasedSignCubeMeasure ι p`. -/
theorem iIndepFun_bangSignVec_biasedSignCubeMeasure (ι : Type*) [Fintype ι]
    (p : ι → unitInterval) :
    iIndepFun (fun (j : ι) (x : ι → Bool) ↦ (Matrix.bangSignVec x j : ℝ))
      (biasedSignCubeMeasure ι p) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hindep := (iIndepFun_eval_biasedSignCubeMeasure ι p).comp (fun _ ↦ f)
    (fun _ ↦ Measurable.of_discrete)
  have heq : (fun (j : ι) ↦ f ∘ (fun (x : ι → Bool) ↦ x j)) =
      fun j x ↦ (Matrix.bangSignVec x j : ℝ) := by
    ext j x
    simp [f, Matrix.bangSignVec_apply]
  rwa [heq] at hindep

/-- Each `Matrix.bangSignVec` coordinate `x ↦ (Matrix.bangSignVec x j : ℝ)` is integrable under
`biasedSignCubeMeasure ι p`. -/
theorem integrable_bangSignVec_biasedSignCubeMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (j : ι) :
    Integrable (fun x : ι → Bool ↦ (Matrix.bangSignVec x j : ℝ)) (biasedSignCubeMeasure ι p) :=
  Integrable.of_finite

/-- The expectation of `x ↦ (Matrix.bangSignVec x j : ℝ)` under `biasedSignCubeMeasure ι p`
equals `2 * (p j : ℝ) - 1`. -/
theorem integral_bangSignVec_biasedSignCubeMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (j : ι) :
    ∫ x, (Matrix.bangSignVec x j : ℝ) ∂biasedSignCubeMeasure ι p = 2 * (p j : ℝ) - 1 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have heq : (fun x : ι → Bool ↦ (Matrix.bangSignVec x j : ℝ)) = fun x ↦ f (x j) := by
    ext x
    simp [f, Matrix.bangSignVec_apply]
  rw [heq, biasedSignCubeMeasure_def,
    MeasureTheory.integral_comp_eval (Measurable.of_discrete.aestronglyMeasurable),
    ProbabilityTheory.integral_bernoulliMeasure]
  simp only [f, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

end BiasedSignCube

/-! ### Uniqueness on Same-Parity Magnitudes and Anti-Concentration -/

section MagnitudeAntiConcentration

private lemma geom_sum_one_tenth_Icc_le (K : ℕ) :
    ∑ r ∈ Finset.Icc 1 K, (1 / 10 : ℝ) ^ r ≤ 1 / 9 := by
  rcases K with _ | K
  · simp
  · have hshift : Finset.Icc 1 (K + 1) = (Finset.range (K + 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hshift, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    have hfactor : ∑ i ∈ Finset.range (K + 1), (1 / 10 : ℝ) ^ (i + 1) =
        (1 / 10 : ℝ) * ∑ i ∈ Finset.range (K + 1), (1 / 10 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor, geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (K + 1) := by positivity
    rw [show (1 / 10 : ℝ) * (((1 / 10 : ℝ) ^ (K + 1) - 1) / (1 / 10 - 1)) =
      (1 - (1 / 10 : ℝ) ^ (K + 1)) / 9 by ring]
    linarith

private lemma abs_lt_ten_zpow_mul_inv_ten_pow {m₀ : ℤ} {x : ℝ} (hx : x ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (hdiff : Real.magnitude x = m₀ - 2 * (k : ℤ)) :
    |x| < (10 : ℝ) ^ m₀ * (1 / 10 : ℝ) ^ k := by
  have hx_lt : |x| < (10 : ℝ) ^ (Real.magnitude x + 1) := (Real.magnitude_spec hx).2
  have hexp : Real.magnitude x + 1 ≤ m₀ + (-(k : ℤ)) := by omega
  have hpow_le : (10 : ℝ) ^ (Real.magnitude x + 1) ≤ (10 : ℝ) ^ (m₀ + (-(k : ℤ))) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  have hpow_eq : (10 : ℝ) ^ (m₀ + (-(k : ℤ))) = (10 : ℝ) ^ m₀ * (1 / 10 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow]
  exact lt_of_lt_of_le hx_lt (hpow_le.trans_eq hpow_eq)

/-- **Super-increasing uniqueness on same-parity magnitudes**: if `R` is a finite index subset on
which `v` is nonzero, `j ↦ Real.magnitude (v j)` is injective, and all magnitudes in `R` share the
same parity, then any two sign assignments `x y : ι → Bool` agreeing outside `R` and yielding the
same inner product `v ⬝ᵥ Matrix.bangSignVec x = v ⬝ᵥ Matrix.bangSignVec y` must be equal. -/
theorem eq_of_dotProduct_bangSignVec_eq {ι : Type*} [Fintype ι] {v : ι → ℝ} {R : Finset ι}
    (hv : ∀ j ∈ R, v j ≠ 0) (hinj : Set.InjOn (fun j ↦ Real.magnitude (v j)) R)
    (hpar : ∀ j ∈ R, ∀ j' ∈ R, (Real.magnitude (v j) - Real.magnitude (v j')) % 2 = 0)
    {x y : ι → Bool} (hagree : ∀ j, j ∉ R → x j = y j)
    (hdot : v ⬝ᵥ Matrix.bangSignVec x = v ⬝ᵥ Matrix.bangSignVec y) :
    x = y := by
  classical
  by_contra hne
  let D : Finset ι := R.filter (fun j ↦ x j ≠ y j)
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext j
    by_cases hjR : j ∈ R
    · by_contra hxy
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨hjR, hxy⟩
      rw [hemp] at hjD
      simp at hjD
    · exact hagree j hjR
  obtain ⟨j₀, hj₀D, hj₀max⟩ := D.exists_max_image (fun j ↦ Real.magnitude (v j)) hD_ne
  have hj₀R : j₀ ∈ R := (Finset.mem_filter.mp hj₀D).1
  have hvj₀ : v j₀ ≠ 0 := hv j₀ hj₀R
  let m₀ : ℤ := Real.magnitude (v j₀)
  let kmap : ι → ℕ := fun j ↦ Int.toNat ((m₀ - Real.magnitude (v j)) / 2)
  have hk_spec : ∀ j ∈ D.erase j₀,
      1 ≤ kmap j ∧ Real.magnitude (v j) = m₀ - 2 * (kmap j : ℤ) := by
    intro j hj
    have hjD : j ∈ D := Finset.mem_of_mem_erase hj
    have hjR : j ∈ R := (Finset.mem_filter.mp hjD).1
    have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
    have hle : Real.magnitude (v j) ≤ m₀ := hj₀max j hjD
    have hm_ne : Real.magnitude (v j) ≠ m₀ := fun hm ↦ hj_ne (hinj hjR hj₀R hm)
    have hlt : Real.magnitude (v j) < m₀ := lt_of_le_of_ne hle hm_ne
    have hmod : (m₀ - Real.magnitude (v j)) % 2 = 0 := hpar j₀ hj₀R j hjR
    have hdiv_pos : 1 ≤ (m₀ - Real.magnitude (v j)) / 2 := by omega
    have hk_coe : (kmap j : ℤ) = (m₀ - Real.magnitude (v j)) / 2 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_⟩
    · exact_mod_cast (by omega : (1 : ℤ) ≤ (kmap j : ℤ))
    · omega
  have hkinj : Set.InjOn kmap (D.erase j₀) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h₁ := (hk_spec j₁ hj₁).2
    have h₂ := (hk_spec j₂ hj₂).2
    have hm_eq : Real.magnitude (v j₁) = Real.magnitude (v j₂) := by
      rw [h₁, h₂, heq]
    exact hinj (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₁)).1
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₂)).1 hm_eq
  let K : ℕ := (D.erase j₀).sup kmap
  have hsub_Icc : (D.erase j₀).image kmap ⊆ Finset.Icc 1 K := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(hk_spec j hj).1, Finset.le_sup hj⟩
  have hsum_lt : ∑ j ∈ D.erase j₀, |v j| < |v j₀| := by
    calc
      ∑ j ∈ D.erase j₀, |v j|
        ≤ ∑ j ∈ D.erase j₀, (10 : ℝ) ^ m₀ * (1 / 10 : ℝ) ^ (kmap j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjR : j ∈ R := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
            exact (abs_lt_ten_zpow_mul_inv_ten_pow (hv j hjR)
              (hk_spec j hj).1 (hk_spec j hj).2).le
      _ = ∑ r ∈ (D.erase j₀).image kmap, (10 : ℝ) ^ m₀ * (1 / 10 : ℝ) ^ r := by
            rw [Finset.sum_image hkinj]
      _ ≤ ∑ r ∈ Finset.Icc 1 K, (10 : ℝ) ^ m₀ * (1 / 10 : ℝ) ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
      _ = (10 : ℝ) ^ m₀ * ∑ r ∈ Finset.Icc 1 K, (1 / 10 : ℝ) ^ r := by
            rw [Finset.mul_sum]
      _ ≤ (10 : ℝ) ^ m₀ * (1 / 9 : ℝ) :=
            mul_le_mul_of_nonneg_left (geom_sum_one_tenth_Icc_le K) (by positivity)
      _ < (10 : ℝ) ^ m₀ := by
            have hm₀ : (0 : ℝ) < (10 : ℝ) ^ m₀ := by positivity
            linarith
      _ ≤ |v j₀| := (Real.magnitude_spec hvj₀).1
  have hdiff_zero : ∑ j ∈ D, v j * (Matrix.bangSignVec x j - Matrix.bangSignVec y j) = 0 := by
    have hall : ∑ j : ι, v j * (Matrix.bangSignVec x j - Matrix.bangSignVec y j) = 0 := by
      have hsub : ∑ j : ι, v j * (Matrix.bangSignVec x j - Matrix.bangSignVec y j) =
          v ⬝ᵥ Matrix.bangSignVec x - v ⬝ᵥ Matrix.bangSignVec y := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, hdot, sub_self]
    rw [← hall]
    refine Finset.sum_subset (Finset.subset_univ D) fun j _ hjD ↦ ?_
    have hxy : x j = y j := by
      by_cases hjR : j ∈ R
      · by_contra hne'
        exact hjD (Finset.mem_filter.mpr ⟨hjR, hne'⟩)
      · exact hagree j hjR
    simp [Matrix.bangSignVec_apply, hxy]
  have hsplit : v j₀ * (Matrix.bangSignVec x j₀ - Matrix.bangSignVec y j₀) =
      - ∑ j ∈ D.erase j₀, v j * (Matrix.bangSignVec x j - Matrix.bangSignVec y j) := by
    have hadd := Finset.add_sum_erase D
      (fun j ↦ v j * (Matrix.bangSignVec x j - Matrix.bangSignVec y j)) hj₀D
    linarith
  have hbang_diff : ∀ j ∈ D, |(Matrix.bangSignVec x j : ℝ) - Matrix.bangSignVec y j| = 2 := by
    intro j hj
    have hne' : x j ≠ y j := (Finset.mem_filter.mp hj).2
    cases hxj : x j <;> cases hyj : y j <;> simp_all [Matrix.bangSignVec_apply] <;> norm_num
  have hmain_le : 2 * |v j₀| ≤ 2 * ∑ j ∈ D.erase j₀, |v j| := by
    calc
      2 * |v j₀|
        = |v j₀ * ((Matrix.bangSignVec x j₀ : ℝ) - Matrix.bangSignVec y j₀)| := by
            rw [abs_mul, hbang_diff j₀ hj₀D, mul_comm]
      _ = |∑ j ∈ D.erase j₀, v j * ((Matrix.bangSignVec x j : ℝ) - Matrix.bangSignVec y j)| := by
            rw [hsplit, abs_neg]
      _ ≤ ∑ j ∈ D.erase j₀, |v j * ((Matrix.bangSignVec x j : ℝ) - Matrix.bangSignVec y j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ D.erase j₀, 2 * |v j| := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [abs_mul, hbang_diff j (Finset.mem_of_mem_erase hj), mul_comm]
      _ = 2 * ∑ j ∈ D.erase j₀, |v j| := by rw [← Finset.mul_sum]
  linarith

/-- **Many-magnitudes anti-concentration inequality** (general bias parameter `q`):
if `v : ι → ℝ` has at least `S` distinct base-10 magnitudes
(`S ≤ (Real.magnitudeSet v Finset.univ).card`) and every coordinate probability satisfies
`(p j : ℝ) ≤ q` and `1 - (p j : ℝ) ≤ q`, then for every `α : ℝ`:
`(biasedSignCubeMeasure ι p).real {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} ≤`
`q ^ ((S + 1) / 2)`. -/
theorem measureReal_dotProduct_bangSignVec_eq_le_of_card_magnitudeSet
    {ι : Type*} [Fintype ι] (v : ι → ℝ) {S : ℕ}
    (hS : S ≤ (Real.magnitudeSet v Finset.univ).card)
    (p : ι → unitInterval) {q : ℝ}
    (hp : ∀ j : ι, (p j : ℝ) ≤ q ∧ 1 - (p j : ℝ) ≤ q) (α : ℝ) :
    (biasedSignCubeMeasure ι p).real {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} ≤
      q ^ ((S + 1) / 2) := by
  classical
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · simp [measureReal_le_one]
  obtain ⟨t, -, ht_card, htv, htinj⟩ := (Real.card_magnitudeSet_ge_iff v Finset.univ S).mp hS
  have ht_ne : t.Nonempty := Finset.card_pos.mp (ht_card ▸ hS_pos)
  obtain ⟨j_wit, -⟩ := ht_ne
  have hq_nonneg : 0 ≤ q := le_trans (p j_wit).property.1 (hp j_wit).1
  let tEven : Finset ι := t.filter (fun j ↦ Real.magnitude (v j) % 2 = 0)
  let tOdd : Finset ι := t.filter (fun j ↦ Real.magnitude (v j) % 2 ≠ 0)
  have hcard_split : tEven.card + tOdd.card = S := by
    rw [← ht_card]
    exact Finset.card_filter_add_card_filter_not (fun j ↦ Real.magnitude (v j) % 2 = 0)
  have hR_exists : ∃ R ⊆ t, R.card = (S + 1) / 2 ∧
      ∀ j ∈ R, ∀ j' ∈ R, (Real.magnitude (v j) - Real.magnitude (v j')) % 2 = 0 := by
    have hcase : (S + 1) / 2 ≤ tEven.card ∨ (S + 1) / 2 ≤ tOdd.card := by omega
    rcases hcase with hE | hO
    · obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hE
      refine ⟨R, hRsub.trans (Finset.filter_subset _ _), hRcard, fun j hj j' hj' ↦ ?_⟩
      have hjE := (Finset.mem_filter.mp (hRsub hj)).2
      have hj'E := (Finset.mem_filter.mp (hRsub hj')).2
      omega
    · obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hO
      refine ⟨R, hRsub.trans (Finset.filter_subset _ _), hRcard, fun j hj j' hj' ↦ ?_⟩
      have hjO := (Finset.mem_filter.mp (hRsub hj)).2
      have hj'O := (Finset.mem_filter.mp (hRsub hj')).2
      rcases Int.emod_two_eq_zero_or_one (Real.magnitude (v j)) with hj0 | hj1
      · exact absurd hj0 hjO
      · rcases Int.emod_two_eq_zero_or_one (Real.magnitude (v j')) with hj'0 | hj'1
        · exact absurd hj'0 hj'O
        · omega
  obtain ⟨R, hRt, hRcard, hRpar⟩ := hR_exists
  have hRv : ∀ j ∈ R, v j ≠ 0 := fun j hj ↦ htv j (hRt hj)
  have hRinj : Set.InjOn (fun j ↦ Real.magnitude (v j)) R := htinj.mono hRt
  let T : Finset (ι → Bool) := Finset.univ.filter (fun w ↦ v ⬝ᵥ Matrix.bangSignVec w = α)
  have hset_T : {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} = (T : Set (ι → Bool)) := by
    ext w
    simp [T]
  let wt : (ι → Bool) → ι → ℝ := fun w j ↦ if w j then (p j : ℝ) else 1 - (p j : ℝ)
  have hwt_nonneg : ∀ w j, 0 ≤ wt w j := fun w j ↦ by
    cases hwj : w j
    · simp only [wt, hwj, Bool.false_eq_true, ↓reduceIte, sub_nonneg]; exact (p j).property.2
    · simp only [wt, hwj, ↓reduceIte]; exact (p j).property.1
  have hwt_le : ∀ w j, wt w j ≤ q := fun w j ↦ by
    cases hwj : w j
    · simp only [wt, hwj, Bool.false_eq_true, ↓reduceIte]; exact (hp j).2
    · simp only [wt, hwj, ↓reduceIte]; exact (hp j).1
  let outside : (ι → Bool) → ({j : ι // j ∉ R} → Bool) := fun w j ↦ w j.val
  let complWt : ({j : ι // j ∉ R} → Bool) → ℝ := fun z ↦
    ∏ j : {j : ι // j ∉ R}, if z j then (p j.val : ℝ) else 1 - (p j.val : ℝ)
  have hcompl_nonneg : ∀ z, 0 ≤ complWt z := fun z ↦
    Finset.prod_nonneg fun j _ ↦ by
      cases z j
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]; exact (p j.val).property.2
      · simp only [↓reduceIte]; exact (p j.val).property.1
  have hprod_split : ∀ w : ι → Bool,
      (∏ j : ι, wt w j) = (∏ j ∈ R, wt w j) * complWt (outside w) := by
    intro w
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ R)]
    congr 1
    · congr 1
      ext j
      simp
    · refine (Finset.prod_coe_sort (Finset.univ.filter (· ∉ R)) (fun j ↦ wt w j)).symm.trans ?_
      let e : {j : ι // j ∈ Finset.univ.filter (· ∉ R)} ≃ {j : ι // j ∉ R} :=
        Equiv.subtypeEquivRight (fun j ↦ by simp)
      refine Fintype.prod_equiv e _ _ fun j ↦ ?_
      cases hw : w j.val <;> simp [wt, outside, e, hw]
  have hfiber_le : ∀ z : {j : ι // j ∉ R} → Bool,
      ∑ w ∈ T.filter (fun w ↦ outside w = z), (∏ j : ι, wt w j) ≤
        q ^ ((S + 1) / 2) * complWt z := by
    intro z
    let Tz := T.filter (fun w ↦ outside w = z)
    have hcard_le : Tz.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      have hw₁' := Finset.mem_filter.mp hw₁
      have hw₂' := Finset.mem_filter.mp hw₂
      have hdot₁ : v ⬝ᵥ Matrix.bangSignVec w₁ = α := (Finset.mem_filter.mp hw₁'.1).2
      have hdot₂ : v ⬝ᵥ Matrix.bangSignVec w₂ = α := (Finset.mem_filter.mp hw₂'.1).2
      have hagree : ∀ j, j ∉ R → w₁ j = w₂ j := fun j hjR ↦
        congrFun (hw₁'.2.trans hw₂'.2.symm) ⟨j, hjR⟩
      exact eq_of_dotProduct_bangSignVec_eq hRv hRinj hRpar hagree (hdot₁.trans hdot₂.symm)
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_le with ⟨w₀, hw₀⟩
    change ∑ w ∈ Tz, (∏ j : ι, wt w j) ≤ q ^ ((S + 1) / 2) * complWt z
    by_cases hw₀_mem : w₀ ∈ Tz
    · have hTz_eq : Tz = {w₀} :=
        Finset.Subset.antisymm hw₀ (Finset.singleton_subset_iff.mpr hw₀_mem)
      rw [hTz_eq, Finset.sum_singleton, hprod_split w₀]
      have hout : outside w₀ = z := (Finset.mem_filter.mp hw₀_mem).2
      rw [hout]
      have hRprod : ∏ j ∈ R, wt w₀ j ≤ q ^ ((S + 1) / 2) := by
        calc
          ∏ j ∈ R, wt w₀ j ≤ ∏ _j ∈ R, q :=
            Finset.prod_le_prod₀ (fun j _ ↦ hwt_nonneg w₀ j) (fun j _ ↦ hwt_le w₀ j)
          _ = q ^ R.card := by simp
          _ = q ^ ((S + 1) / 2) := by rw [hRcard]
      exact mul_le_mul_of_nonneg_right hRprod (hcompl_nonneg z)
    · have hTz_empty : Tz = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hw₀_mem (Finset.mem_singleton.mp (hw₀ hw) ▸ hw)
      rw [hTz_empty, Finset.sum_empty]
      exact mul_nonneg (pow_nonneg hq_nonneg _) (hcompl_nonneg z)
  have hsum_compl : ∑ z : {j : ι // j ∉ R} → Bool, complWt z = 1 := by
    let f : {j : ι // j ∉ R} → Bool → ℝ :=
      fun j b ↦ if b then (p j.val : ℝ) else 1 - (p j.val : ℝ)
    change ∑ z : {j : ι // j ∉ R} → Bool, ∏ j : {j : ι // j ∉ R}, f j (z j) = 1
    rw [← Fintype.prod_sum f]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [f]
  calc
    (biasedSignCubeMeasure ι p).real {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α}
      = (biasedSignCubeMeasure ι p).real (T : Set (ι → Bool)) := by rw [hset_T]
    _ = ∑ w ∈ T, ∏ j : ι, wt w j := biasedSignCubeMeasure_real_finset p T
    _ = ∑ z : {j : ι // j ∉ R} → Bool,
          ∑ w ∈ T.filter (fun w ↦ outside w = z), ∏ j : ι, wt w j := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (g := outside) (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ ∑ z : {j : ι // j ∉ R} → Bool, q ^ ((S + 1) / 2) * complWt z :=
        Finset.sum_le_sum fun z _ ↦ hfiber_le z
    _ = q ^ ((S + 1) / 2) * ∑ z : {j : ι // j ∉ R} → Bool, complWt z := by
        rw [Finset.mul_sum]
    _ = q ^ ((S + 1) / 2) := by rw [hsum_compl, mul_one]

/-- **Many-magnitudes anti-concentration inequality** (`[1 / 3, 2 / 3]` bias specialization):
if `v : ι → ℝ` has at least `S` distinct base-10 magnitudes and every coordinate probability
`p j` lies in `[1 / 3, 2 / 3]`, then for every `α : ℝ`,
`(biasedSignCubeMeasure ι p).real {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} ≤`
`(2 / 3 : ℝ) ^ ((S + 1) / 2)`. -/
theorem measureReal_dotProduct_bangSignVec_eq_le_of_mem_Icc
    {ι : Type*} [Fintype ι] (v : ι → ℝ) {S : ℕ}
    (hS : S ≤ (Real.magnitudeSet v Finset.univ).card)
    (p : ι → unitInterval)
    (hp : ∀ j : ι, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) (α : ℝ) :
    (biasedSignCubeMeasure ι p).real {w : ι → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} ≤
      (2 / 3 : ℝ) ^ ((S + 1) / 2) :=
  measureReal_dotProduct_bangSignVec_eq_le_of_card_magnitudeSet v hS p
    (q := 2 / 3) (fun j ↦ ⟨(hp j).2, by linarith [(hp j).1]⟩) α

end MagnitudeAntiConcentration

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fin2_ten_one_card_magnitudeSet :
    (Real.magnitudeSet (![10, 1] : Fin 2 → ℝ) Finset.univ).card = 2 := by
  have hmag10 : Real.magnitude (10 : ℝ) = 1 := by simpa using Real.magnitude_ten_zpow 1
  have hmag1 : Real.magnitude (1 : ℝ) = 0 := by simpa using Real.magnitude_ten_zpow 0
  have hmagSet : Real.magnitudeSet (![10, 1] : Fin 2 → ℝ) Finset.univ = ({1, 0} : Finset ℤ) := by
    ext m
    rw [Real.mem_magnitudeSet_iff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, -, rfl⟩
      fin_cases j
      · left; exact hmag10
      · right; exact hmag1
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by simpa using hmag10⟩
      · exact ⟨1, by norm_num, by simpa using hmag1⟩
  rw [hmagSet, Finset.card_pair (by decide)]

private lemma fin2_ten_one_event_eq :
    {w : Fin 2 → Bool | (![10, 1] : Fin 2 → ℝ) ⬝ᵥ Matrix.bangSignVec w = 11} =
      ({![true, true]} : Finset (Fin 2 → Bool)) := by
  ext w
  simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff,
    dotProduct, Fin.sum_univ_two, Matrix.bangSignVec_apply]
  cases hw0 : w 0 <;> cases hw1 : w 1
  · constructor
    · intro h; simp at h; norm_num at h
    · intro h; have h0 := congrFun h 0; simp_all
  · constructor
    · intro h; simp at h; norm_num at h
    · intro h; have h0 := congrFun h 0; simp_all
  · constructor
    · intro h; simp at h; norm_num at h
    · intro h; have h1 := congrFun h 1; simp_all
  · constructor
    · intro _; ext j; fin_cases j <;> simp [hw0, hw1]
    · intro _; simp; norm_num

/-- Non-vacuity witness on `Fin 2`: `v = ![10, 1]` has `2` distinct magnitudes (`1` and `0`),
`p = ![2 / 3, 1 / 2]` lies in `[1 / 3, 2 / 3]`, and the event `v ⬝ᵥ Matrix.bangSignVec w = 11`
has exact probability `1 / 3 ≤ (2 / 3) ^ ((2 + 1) / 2) = 2 / 3`. -/
theorem biasedSignCube_fin2_witness :
    let v : Fin 2 → ℝ := ![10, 1]
    let p : Fin 2 → unitInterval := ![⟨2 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    (Real.magnitudeSet v Finset.univ).card = 2 ∧
      (∀ j : Fin 2, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) ∧
      (biasedSignCubeMeasure (Fin 2) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 11} = 1 / 3 ∧
      (biasedSignCubeMeasure (Fin 2) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 11} ≤
        (2 / 3 : ℝ) ^ ((2 + 1) / 2) := by
  intro v p
  have hcard : (Real.magnitudeSet v Finset.univ).card = 2 := fin2_ten_one_card_magnitudeSet
  have hp : ∀ j : Fin 2, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ) := fun j ↦ by
    fin_cases j <;> simp [p] <;> norm_num
  have hprob : (biasedSignCubeMeasure (Fin 2) p).real
      {w | v ⬝ᵥ Matrix.bangSignVec w = 11} = 1 / 3 := by
    rw [show {w | v ⬝ᵥ Matrix.bangSignVec w = 11} =
        ({![true, true]} : Finset (Fin 2 → Bool)) from fin2_ten_one_event_eq,
      biasedSignCubeMeasure_real_finset, Finset.sum_singleton, Fin.prod_univ_two]
    simp [p]
    norm_num
  refine ⟨hcard, hp, hprob, ?_⟩
  exact measureReal_dotProduct_bangSignVec_eq_le_of_mem_Icc v hcard.ge p hp 11

/-- Sharpness witness 1 (dropping `p j ∈ [1 / 3, 2 / 3]`): for `v = ![10, 1]` with
`2` distinct magnitudes and `p = ![5 / 6, 5 / 6]`, the probability of
`v ⬝ᵥ Matrix.bangSignVec w = 11` is `25 / 36 > (2 / 3) ^ ((2 + 1) / 2) = 2 / 3`. -/
theorem biasedSignCube_not_mem_Icc_sharpness_witness :
    let v : Fin 2 → ℝ := ![10, 1]
    let p : Fin 2 → unitInterval := ![⟨5 / 6, by norm_num⟩, ⟨5 / 6, by norm_num⟩]
    (Real.magnitudeSet v Finset.univ).card = 2 ∧
      ¬ (∀ j : Fin 2, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) ∧
      (biasedSignCubeMeasure (Fin 2) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 11} = 25 / 36 ∧
      (2 / 3 : ℝ) ^ ((2 + 1) / 2) <
        (biasedSignCubeMeasure (Fin 2) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 11} := by
  intro v p
  have hcard : (Real.magnitudeSet v Finset.univ).card = 2 := fin2_ten_one_card_magnitudeSet
  have hnot_hp : ¬ (∀ j : Fin 2, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) := by
    intro h
    have h0 := (h 0).2
    simp [p] at h0
    norm_num at h0
  have hprob : (biasedSignCubeMeasure (Fin 2) p).real
      {w | v ⬝ᵥ Matrix.bangSignVec w = 11} = 25 / 36 := by
    rw [show {w | v ⬝ᵥ Matrix.bangSignVec w = 11} =
        ({![true, true]} : Finset (Fin 2 → Bool)) from fin2_ten_one_event_eq,
      biasedSignCubeMeasure_real_finset, Finset.sum_singleton, Fin.prod_univ_two]
    simp [p]
    norm_num
  refine ⟨hcard, hnot_hp, hprob, ?_⟩
  rw [hprob]
  norm_num

/-- Sharpness witness 2 (replacing distinct-magnitude count with nonzero support size `S`):
for `v = fun _ : Fin 5 ↦ (1 : ℝ)` and `p = fun _ : Fin 5 ↦ ⟨2 / 3, ...⟩`, `v` has `5` nonzero
coordinates (`(Finset.univ.filter (fun j ↦ v j ≠ 0)).card = 5`) but only `1` magnitude, and the
probability of `v ⬝ᵥ Matrix.bangSignVec w = 3` is `80 / 243 > 8 / 27 = (2 / 3) ^ ((5 + 1) / 2)`. -/
theorem biasedSignCube_support_not_magnitude_sharpness_witness :
    let v : Fin 5 → ℝ := fun _ ↦ 1
    let p : Fin 5 → unitInterval := fun _ ↦ ⟨2 / 3, by norm_num⟩
    (Finset.univ.filter (fun j : Fin 5 ↦ v j ≠ 0)).card = 5 ∧
      (Real.magnitudeSet v Finset.univ).card = 1 ∧
      (∀ j : Fin 5, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) ∧
      (biasedSignCubeMeasure (Fin 5) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 3} = 80 / 243 ∧
      (2 / 3 : ℝ) ^ ((5 + 1) / 2) <
        (biasedSignCubeMeasure (Fin 5) p).real {w | v ⬝ᵥ Matrix.bangSignVec w = 3} := by
  intro v p
  have hsupp : (Finset.univ.filter (fun j : Fin 5 ↦ v j ≠ 0)).card = 5 := by
    have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ v j ≠ 0) = Finset.univ := by
      ext j; simp [v]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hmag1 : Real.magnitude (1 : ℝ) = 0 := by
    simpa using Real.magnitude_ten_zpow 0
  have hmagSet : Real.magnitudeSet v Finset.univ = ({0} : Finset ℤ) := by
    ext m
    rw [Real.mem_magnitudeSet_iff]
    simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact hmag1
    · rintro rfl
      exact ⟨0, by norm_num [v], hmag1⟩
  have hmag_card : (Real.magnitudeSet v Finset.univ).card = 1 := by
    rw [hmagSet, Finset.card_singleton]
  have hp : ∀ j : Fin 5, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ) := fun _ ↦ by
    simp [p]; norm_num
  let singleFalse : Fin 5 → (Fin 5 → Bool) := fun i j ↦ decide (j ≠ i)
  have hsingle_inj : Function.Injective singleFalse := by
    intro i₁ i₂ h
    have hi₁ := congrFun h i₁
    simp only [singleFalse, ne_eq, not_true_eq_false, decide_false] at hi₁
    by_contra hne
    simp [hne] at hi₁
  have hevent : {w : Fin 5 → Bool | v ⬝ᵥ Matrix.bangSignVec w = 3} =
      ((Finset.univ.image singleFalse : Finset (Fin 5 → Bool)) : Set (Fin 5 → Bool)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    let Ttrue : Finset (Fin 5) := Finset.univ.filter (fun j ↦ w j = true)
    let Tfalse : Finset (Fin 5) := Finset.univ.filter (fun j ↦ w j = false)
    have hsplit_card : Ttrue.card + Tfalse.card = 5 := by
      have hdisj : Finset.univ.filter (fun j ↦ w j ≠ true) = Tfalse := by
        ext j; cases w j <;> simp [Tfalse]
      rw [← hdisj, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hdot_eq : v ⬝ᵥ Matrix.bangSignVec w = (Ttrue.card : ℝ) - (Tfalse.card : ℝ) := by
      have hterm : ∀ j : Fin 5, v j * (Matrix.bangSignVec w j : ℝ) =
          (if w j = true then (1 : ℝ) else 0) - (if w j = false then (1 : ℝ) else 0) := by
        intro j
        cases hwj : w j <;> simp [v, Matrix.bangSignVec_apply, hwj]
      simp only [dotProduct, hterm, Finset.sum_sub_distrib, Finset.sum_boole, Ttrue, Tfalse]
    constructor
    · intro hdot
      rw [hdot_eq] at hdot
      have hcard_eq : (Ttrue.card : ℝ) - (Tfalse.card : ℝ) = 3 := hdot
      have hfalse_card : Tfalse.card = 1 := by
        have h1 : (Ttrue.card : ℤ) - (Tfalse.card : ℤ) = 3 := by exact_mod_cast hcard_eq
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hfalse_card
      refine ⟨i, ?_⟩
      ext j
      have hjmem : j ∈ Tfalse ↔ j = i := by rw [hi, Finset.mem_singleton]
      simp only [Tfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
      by_cases hji : j = i
      · subst hji
        simp [singleFalse, hjmem.mpr rfl]
      · have hjtrue : w j = true := by
          cases hwj : w j
          · exact absurd (hjmem.mp hwj) hji
          · rfl
        simp [singleFalse, hji, hjtrue]
    · rintro ⟨i, rfl⟩
      have hTfalse : Tfalse = {i} := by
        ext j
        simp [Tfalse, singleFalse]
      have hfalse_card : Tfalse.card = 1 := by rw [hTfalse, Finset.card_singleton]
      have htrue_card : Ttrue.card = 4 := by omega
      rw [hdot_eq, htrue_card, hfalse_card]
      norm_num
  have hprob : (biasedSignCubeMeasure (Fin 5) p).real
      {w | v ⬝ᵥ Matrix.bangSignVec w = 3} = 80 / 243 := by
    rw [hevent, biasedSignCubeMeasure_real_finset,
      Finset.sum_image (fun i₁ _ i₂ _ h ↦ hsingle_inj h)]
    have hterm : ∀ i : Fin 5,
        (∏ j : Fin 5, if singleFalse i j then (p j : ℝ) else 1 - (p j : ℝ)) = 16 / 243 := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : (if singleFalse i i then (p i : ℝ) else 1 - (p i : ℝ)) = 1 / 3 := by
        simp [singleFalse, p]
        norm_num
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (if singleFalse i j then (p j : ℝ) else 1 - (p j : ℝ)) = (2 / 3 : ℝ) ^ 4 := by
        have hcon : ∏ j ∈ Finset.univ.erase i,
            (if singleFalse i j then (p j : ℝ) else 1 - (p j : ℝ)) =
            ∏ _j ∈ Finset.univ.erase i, (2 / 3 : ℝ) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [singleFalse, hji, p]
        rw [hcon, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [hi_val, hrest]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp
    norm_num
  refine ⟨hsupp, hmag_card, hp, hprob, ?_⟩
  rw [hprob]
  norm_num

end Witnesses

end ProbabilityTheory
