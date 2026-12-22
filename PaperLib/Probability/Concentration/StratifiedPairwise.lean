module

public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Stratified Multi-Class Pairwise Risk Unbiasedness and McDiarmid Concentration

Non-asymptotic concentration and exact expectation calculus for multi-class stratified pairwise
empirical risk estimators on `X : κ × Fin m → α` under the product sample law
`stratifiedSampleMeasure μ m = Measure.pi fun p ↦ μ p.1`:

1. **Stratified sample measure and pairwise risk functionals**: `stratifiedSampleMeasure`,
   `map_pair_stratifiedSampleMeasure`, population means `crossStratumPairwiseMean`,
   `withinStratumPairwiseMean`, `stratifiedPairwiseMean`, and empirical estimators
   `empiricalCrossStratumPairwise`, `empiricalWithinStratumPairwise`,
   `empiricalStratifiedPairwise`.
2. **Measurability, integrability, and exact unbiasedness**: exact expectation identities under
   `2 ≤ Fintype.card κ, 1 ≤ m` (cross-stratum), `1 ≤ Fintype.card κ, 2 ≤ m` (within-stratum), and
   `2 ≤ Fintype.card κ, 2 ≤ m` (combined).
3. **Bounded-differences sensitivity and McDiarmid concentration**: single-coordinate constants
   `2 * Bdiff / (K * m)`, `2 * Bsame / (K * m)`, and `2 * (Bdiff + Bsame) / (K * m)`, Efron–Stein
   variance bound, sub-Gaussian MGF, exponential moment, McDiarmid tail, and `(1 - δ)` confidence
   bound.

## Main declarations

* `ProbabilityTheory.stratifiedSampleMeasure`, `ProbabilityTheory.map_eval_stratifiedSampleMeasure`,
  `ProbabilityTheory.map_pair_stratifiedSampleMeasure`,
  `ProbabilityTheory.ae_all_mem_stratifiedSampleMeasure`
* `ProbabilityTheory.crossStratumPairwiseMean`, `ProbabilityTheory.withinStratumPairwiseMean`,
  `ProbabilityTheory.stratifiedPairwiseMean`, `ProbabilityTheory.empiricalCrossStratumPairwise`,
  `ProbabilityTheory.empiricalWithinStratumPairwise`,
  `ProbabilityTheory.empiricalStratifiedPairwise`
* `ProbabilityTheory.integral_empiricalCrossStratumPairwise_eq`,
  `ProbabilityTheory.integral_empiricalWithinStratumPairwise_eq`,
  `ProbabilityTheory.integral_empiricalStratifiedPairwise_eq`,
  `ProbabilityTheory.integral_empiricalStratifiedPairwise_eq_of_abs_sub_le`
* `ProbabilityTheory.hasBoundedDifferences_empiricalCrossStratumPairwise`,
  `ProbabilityTheory.hasBoundedDifferences_empiricalWithinStratumPairwise`,
  `ProbabilityTheory.hasBoundedDifferences_empiricalStratifiedPairwise`,
  `ProbabilityTheory.variance_empiricalStratifiedPairwise_le`,
  `ProbabilityTheory.hasSubgaussianMGF_empiricalStratifiedPairwise_sub`,
  `ProbabilityTheory.integral_exp_mul_empiricalStratifiedPairwise_sub_le`,
  `ProbabilityTheory.measureReal_abs_empiricalStratifiedPairwise_sub_ge_le`,
  `ProbabilityTheory.measureReal_abs_empiricalStratifiedPairwise_sub_ge_le_of_mem_Icc`,
  `ProbabilityTheory.measureReal_abs_empiricalStratifiedPairwise_sub_le_ge_of_mem_Icc`

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Stratified Sample Measure and Pairwise Risk Functionals -/

section Defs

variable {κ α : Type*} [Fintype κ]

/-- Stratified multi-class sample measure on `κ × Fin m → α` drawing `m` independent observations
from `μ k` within each stratum `k : κ`. -/
def stratifiedSampleMeasure [MeasurableSpace α] (μ : κ → Measure α) (m : ℕ) :
    Measure (κ × Fin m → α) := Measure.pi fun p ↦ μ p.1

theorem stratifiedSampleMeasure_def [MeasurableSpace α] (μ : κ → Measure α) (m : ℕ) :
    stratifiedSampleMeasure μ m = Measure.pi fun p ↦ μ p.1 := by rfl

/-- Probability measure instance for `stratifiedSampleMeasure` when all stratum laws are
probability measures. -/
instance instIsProbabilityMeasureStratifiedSampleMeasure [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (m : ℕ) :
    IsProbabilityMeasure (stratifiedSampleMeasure μ m) := by
  rw [stratifiedSampleMeasure_def]; infer_instance

/-- Sigma-finite measure instance for `stratifiedSampleMeasure` when all stratum laws are
sigma-finite. -/
instance instSigmaFiniteStratifiedSampleMeasure [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, SigmaFinite (μ k)] (m : ℕ) : SigmaFinite (stratifiedSampleMeasure μ m) := by
  rw [stratifiedSampleMeasure_def]; infer_instance

/-- Population cross-stratum pairwise mean over all ordered distinct stratum pairs `j ≠ i`. -/
def crossStratumPairwiseMean [MeasurableSpace α] (μ : κ → Measure α) (hdiff : α × α → ℝ) : ℝ :=
  let _ : DecidableEq κ := Classical.decEq κ
  ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ)⁻¹ *
    ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∫ p, hdiff p ∂(μ i).prod (μ j)

theorem crossStratumPairwiseMean_def [DecidableEq κ] [MeasurableSpace α] (μ : κ → Measure α)
    (hdiff : α × α → ℝ) : crossStratumPairwiseMean μ hdiff =
      ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∫ p, hdiff p ∂(μ i).prod (μ j) := by
  dsimp [crossStratumPairwiseMean]; rw [Subsingleton.elim (Classical.decEq κ) ‹DecidableEq κ›]

/-- Population within-stratum pairwise mean over all strata `k : κ`. -/
def withinStratumPairwiseMean [MeasurableSpace α] (μ : κ → Measure α) (hsame : α × α → ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, ∫ p, hsame p ∂(μ k).prod (μ k)

theorem withinStratumPairwiseMean_def [MeasurableSpace α] (μ : κ → Measure α) (hsame : α × α → ℝ) :
    withinStratumPairwiseMean μ hsame =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, ∫ p, hsame p ∂(μ k).prod (μ k) := by rfl

/-- Combined population stratified pairwise mean adding cross-stratum and within-stratum means. -/
def stratifiedPairwiseMean [MeasurableSpace α] (μ : κ → Measure α) (hdiff hsame : α × α → ℝ) : ℝ :=
  crossStratumPairwiseMean μ hdiff + withinStratumPairwiseMean μ hsame

theorem stratifiedPairwiseMean_def [MeasurableSpace α] (μ : κ → Measure α)
    (hdiff hsame : α × α → ℝ) : stratifiedPairwiseMean μ hdiff hsame =
      crossStratumPairwiseMean μ hdiff + withinStratumPairwiseMean μ hsame := by rfl

/-- Unbiased empirical cross-stratum pairwise estimator over distinct strata `j ≠ i`. -/
def empiricalCrossStratumPairwise {m : ℕ} (hdiff : α × α → ℝ) (X : κ × Fin m → α) : ℝ :=
  let _ : DecidableEq κ := Classical.decEq κ
  ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ)⁻¹ *
    ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m, hdiff (X (i, r), X (j, s))

theorem empiricalCrossStratumPairwise_def [DecidableEq κ] {m : ℕ} (hdiff : α × α → ℝ)
    (X : κ × Fin m → α) : empiricalCrossStratumPairwise hdiff X =
      ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m,
          hdiff (X (i, r), X (j, s)) := by
  dsimp [empiricalCrossStratumPairwise]; rw [Subsingleton.elim (Classical.decEq κ) ‹DecidableEq κ›]

/-- Unbiased empirical within-stratum pairwise estimator over off-diagonal pairs `s ≠ r`. -/
def empiricalWithinStratumPairwise {m : ℕ} (hsame : α × α → ℝ) (X : κ × Fin m → α) : ℝ :=
  ((Fintype.card κ * m * (m - 1) : ℕ) : ℝ)⁻¹ *
    ∑ k : κ, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, hsame (X (k, r), X (k, s))

theorem empiricalWithinStratumPairwise_def {m : ℕ} (hsame : α × α → ℝ) (X : κ × Fin m → α) :
    empiricalWithinStratumPairwise hsame X =
      ((Fintype.card κ * m * (m - 1) : ℕ) : ℝ)⁻¹ *
        ∑ k : κ, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, hsame (X (k, r), X (k, s)) := by rfl

/-- Combined unbiased empirical stratified pairwise estimator. -/
def empiricalStratifiedPairwise {m : ℕ} (hdiff hsame : α × α → ℝ) (X : κ × Fin m → α) : ℝ :=
  empiricalCrossStratumPairwise hdiff X + empiricalWithinStratumPairwise hsame X

theorem empiricalStratifiedPairwise_def {m : ℕ} (hdiff hsame : α × α → ℝ) (X : κ × Fin m → α) :
    empiricalStratifiedPairwise hdiff hsame X =
      empiricalCrossStratumPairwise hdiff X + empiricalWithinStratumPairwise hsame X := by rfl

@[simp, grind =]
theorem stratifiedPairwiseMean_zero [MeasurableSpace α] (μ : κ → Measure α) :
    stratifiedPairwiseMean μ (0 : α × α → ℝ) (0 : α × α → ℝ) = 0 := by
  classical simp [stratifiedPairwiseMean_def, crossStratumPairwiseMean_def,
    withinStratumPairwiseMean_def]

@[simp, grind =]
theorem empiricalStratifiedPairwise_zero {m : ℕ} (X : κ × Fin m → α) :
    empiricalStratifiedPairwise (0 : α × α → ℝ) (0 : α × α → ℝ) X = 0 := by
  classical simp [empiricalStratifiedPairwise_def, empiricalCrossStratumPairwise_def,
    empiricalWithinStratumPairwise_def]

@[simp]
theorem empiricalCrossStratumPairwise_const {m : ℕ} (hm : 1 ≤ m) (hκ : 2 ≤ Fintype.card κ) (c : ℝ)
    (X : κ × Fin m → α) : empiricalCrossStratumPairwise (fun _ : α × α ↦ c) X = c := by
  classical
  have hne : ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) 2)).ne'
  rw [empiricalCrossStratumPairwise_def]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hcast : (Fintype.card κ : ℝ) * (((Fintype.card κ - 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) * c))) =
      ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ) * c := by push_cast; ring
  rw [hcast, inv_mul_cancel_left₀ hne]

end Defs

/-! ### 2. Distinct-Coordinate Marginals, Measurability, and Unbiasedness -/

section Unbiased

variable {κ α : Type*} [Fintype κ] [MeasurableSpace α]

/-- Pushing `stratifiedSampleMeasure μ m` forward by `X ↦ X p` recovers `μ p.1`. -/
@[simp]
theorem map_eval_stratifiedSampleMeasure (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    {m : ℕ} (p : κ × Fin m) :
    (stratifiedSampleMeasure μ m).map (fun X : κ × Fin m → α ↦ X p) = μ p.1 := by
  rw [stratifiedSampleMeasure_def]
  exact (measurePreserving_eval (fun q : κ × Fin m ↦ μ q.1) p).map_eq

/-- **Distinct-coordinate joint marginal law.** For `p ≠ q`, pushing `stratifiedSampleMeasure μ m`
forward along `X ↦ (X p, X q)` yields `(μ p.1).prod (μ q.1)`. -/
theorem map_pair_stratifiedSampleMeasure (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    {m : ℕ} {p q : κ × Fin m} (hpq : p ≠ q) :
    (stratifiedSampleMeasure μ m).map (fun X : κ × Fin m → α ↦ (X p, X q)) =
      (μ p.1).prod (μ q.1) := by
  let ν : κ × Fin m → Measure α := fun r ↦ μ r.1
  have hind := (iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id).indepFun hpq
  rw [stratifiedSampleMeasure_def, hind.map_prod_eq_prod_map_map
    (measurable_pi_apply p).aemeasurable (measurable_pi_apply q).aemeasurable,
    (measurePreserving_eval ν p).map_eq, (measurePreserving_eval ν q).map_eq]

/-- Almost-everywhere support propagation from `μ k` to all `K * m` sample coordinates. -/
theorem ae_all_mem_stratifiedSampleMeasure (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    (m : ℕ) {Ω : Set α} (hΩ : ∀ k, ∀ᵐ x ∂μ k, x ∈ Ω) :
    ∀ᵐ X ∂stratifiedSampleMeasure μ m, ∀ p : κ × Fin m, X p ∈ Ω := by
  rw [stratifiedSampleMeasure_def, ae_all_iff]
  exact fun p ↦ (measurePreserving_eval (fun q : κ × Fin m ↦ μ q.1) p).quasiMeasurePreserving.ae
    (hΩ p.1)

/-- Measurability of `empiricalCrossStratumPairwise` for measurable kernels. -/
theorem measurable_empiricalCrossStratumPairwise {m : ℕ} {hdiff : α × α → ℝ}
    (hhdiff : Measurable hdiff) :
    Measurable (empiricalCrossStratumPairwise (κ := κ) (m := m) hdiff) := by
  classical
  rw [show empiricalCrossStratumPairwise (κ := κ) (m := m) hdiff = _ from
    funext (empiricalCrossStratumPairwise_def hdiff)]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun s _ ↦
      hhdiff.comp ((measurable_pi_apply (i, r)).prodMk (measurable_pi_apply (j, s))))

/-- Measurability of `empiricalWithinStratumPairwise` for measurable kernels. -/
theorem measurable_empiricalWithinStratumPairwise {m : ℕ} {hsame : α × α → ℝ}
    (hhsame : Measurable hsame) :
    Measurable (empiricalWithinStratumPairwise (κ := κ) (m := m) hsame) := by
  rw [show empiricalWithinStratumPairwise (κ := κ) (m := m) hsame = _ from
    funext (empiricalWithinStratumPairwise_def hsame)]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun r _ ↦
    Finset.measurable_sum _ fun s _ ↦
      hhsame.comp ((measurable_pi_apply (k, r)).prodMk (measurable_pi_apply (k, s))))

/-- Measurability of `empiricalStratifiedPairwise` for measurable kernels. -/
theorem measurable_empiricalStratifiedPairwise {m : ℕ} {hdiff hsame : α × α → ℝ}
    (hhdiff : Measurable hdiff) (hhsame : Measurable hsame) :
    Measurable (empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame) := by
  rw [show empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame = _ from
    funext (empiricalStratifiedPairwise_def hdiff hsame)]
  exact (measurable_empiricalCrossStratumPairwise hhdiff).add
    (measurable_empiricalWithinStratumPairwise hhsame)

private lemma integrable_pair_ne (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    {m : ℕ} {p q : κ × Fin m} (hpq : p ≠ q) {h : α × α → ℝ}
    (hint : Integrable h ((μ p.1).prod (μ q.1))) :
    Integrable (fun X : κ × Fin m → α ↦ h (X p, X q)) (stratifiedSampleMeasure μ m) := by
  rw [← map_pair_stratifiedSampleMeasure μ hpq] at hint
  exact hint.comp_measurable ((measurable_pi_apply p).prodMk (measurable_pi_apply q))

private lemma integral_pair_ne (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    {m : ℕ} {p q : κ × Fin m} (hpq : p ≠ q) {h : α × α → ℝ} (hh : Measurable h) :
    ∫ X, h (X p, X q) ∂stratifiedSampleMeasure μ m = ∫ z, h z ∂(μ p.1).prod (μ q.1) := by
  rw [← map_pair_stratifiedSampleMeasure μ hpq,
    integral_map ((measurable_pi_apply p).prodMk (measurable_pi_apply q)).aemeasurable
      hh.aestronglyMeasurable]

/-- Integrability of `empiricalCrossStratumPairwise` under `stratifiedSampleMeasure μ m`. -/
theorem integrable_empiricalCrossStratumPairwise (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] {m : ℕ} {hdiff : α × α → ℝ}
    (hint : ∀ i j : κ, i ≠ j → Integrable hdiff ((μ i).prod (μ j))) :
    Integrable (empiricalCrossStratumPairwise (κ := κ) (m := m) hdiff)
      (stratifiedSampleMeasure μ m) := by
  classical
  rw [show empiricalCrossStratumPairwise (κ := κ) (m := m) hdiff = _ from
    funext (empiricalCrossStratumPairwise_def hdiff)]
  refine (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ ?_).const_mul _
  exact integrable_pair_ne μ (fun h ↦ (Finset.mem_erase.mp hj).1 (Prod.ext_iff.mp h).1.symm)
    (hint i j (Finset.mem_erase.mp hj).1.symm)

/-- Integrability of `empiricalWithinStratumPairwise` under `stratifiedSampleMeasure μ m`. -/
theorem integrable_empiricalWithinStratumPairwise (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] {m : ℕ} {hsame : α × α → ℝ}
    (hint : ∀ k : κ, Integrable hsame ((μ k).prod (μ k))) :
    Integrable (empiricalWithinStratumPairwise (κ := κ) (m := m) hsame)
      (stratifiedSampleMeasure μ m) := by
  rw [show empiricalWithinStratumPairwise (κ := κ) (m := m) hsame = _ from
    funext (empiricalWithinStratumPairwise_def hsame)]
  refine (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s hs ↦ ?_).const_mul _
  exact integrable_pair_ne μ (fun h ↦ (Finset.mem_erase.mp hs).1 (Prod.ext_iff.mp h).2.symm)
    (hint k)

/-- Integrability of `empiricalStratifiedPairwise` under `stratifiedSampleMeasure μ m`. -/
theorem integrable_empiricalStratifiedPairwise (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] {m : ℕ} {hdiff hsame : α × α → ℝ}
    (hIdiff : ∀ i j : κ, i ≠ j → Integrable hdiff ((μ i).prod (μ j)))
    (hIsame : ∀ k : κ, Integrable hsame ((μ k).prod (μ k))) :
    Integrable (empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame)
      (stratifiedSampleMeasure μ m) := by
  rw [show empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame = _ from
    funext (empiricalStratifiedPairwise_def hdiff hsame)]
  exact (integrable_empiricalCrossStratumPairwise μ hIdiff).add
    (integrable_empiricalWithinStratumPairwise μ hIsame)

/-- **Exact unbiasedness of `empiricalCrossStratumPairwise`** (`2 ≤ Fintype.card κ`, `1 ≤ m`). -/
theorem integral_empiricalCrossStratumPairwise_eq (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 1 ≤ m)
    {hdiff : α × α → ℝ} (hhdiff : Measurable hdiff)
    (hint : ∀ i j : κ, i ≠ j → Integrable hdiff ((μ i).prod (μ j))) :
    ∫ X, empiricalCrossStratumPairwise hdiff X ∂stratifiedSampleMeasure μ m =
      crossStratumPairwiseMean μ hdiff := by
  classical
  simp_rw [empiricalCrossStratumPairwise_def, crossStratumPairwiseMean_def]
  have hIt : ∀ (i j : κ), j ∈ Finset.univ.erase i → ∀ (r s : Fin m),
      Integrable (fun X : κ × Fin m → α ↦ hdiff (X (i, r), X (j, s)))
        (stratifiedSampleMeasure μ m) := fun i j hj _ _ ↦
    integrable_pair_ne μ (fun h ↦ (Finset.mem_erase.mp hj).1 (Prod.ext_iff.mp h).1.symm)
      (hint i j (Finset.mem_erase.mp hj).1.symm)
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hIt i j hj r s]
  have hsum : (∑ i : κ, ∫ X, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m,
      hdiff (X (i, r), X (j, s)) ∂stratifiedSampleMeasure μ m) =
        (m : ℝ) ^ 2 * ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∫ z, hdiff z ∂(μ i).prod (μ j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hIt i j hj r s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hIt i j hj r s]
    have hr : ∀ r : Fin m, ∫ X, ∑ s : Fin m, hdiff (X (i, r), X (j, s))
        ∂stratifiedSampleMeasure μ m = (m : ℝ) * ∫ z, hdiff z ∂(μ i).prod (μ j) := fun r ↦ by
      rw [integral_finsetSum _ fun s _ ↦ hIt i j hj r s,
        Finset.sum_congr rfl fun s _ ↦ integral_pair_ne μ
          (fun h ↦ (Finset.mem_erase.mp hj).1 (Prod.ext_iff.mp h).1.symm) hhdiff]
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hK_ne : ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  rw [hsum, show ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ) =
    ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ) * (m : ℝ) ^ 2 by push_cast; ring]
  field_simp [hm_ne, hK_ne]

/-- **Exact unbiasedness of `empiricalWithinStratumPairwise`** (`1 ≤ Fintype.card κ`, `2 ≤ m`). -/
theorem integral_empiricalWithinStratumPairwise_eq (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 1 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {hsame : α × α → ℝ} (hhsame : Measurable hsame)
    (hint : ∀ k : κ, Integrable hsame ((μ k).prod (μ k))) :
    ∫ X, empiricalWithinStratumPairwise hsame X ∂stratifiedSampleMeasure μ m =
      withinStratumPairwiseMean μ hsame := by
  simp_rw [empiricalWithinStratumPairwise_def, withinStratumPairwiseMean_def]
  have hIt : ∀ (k : κ) (r s : Fin m), s ∈ Finset.univ.erase r →
      Integrable (fun X : κ × Fin m → α ↦ hsame (X (k, r), X (k, s)))
        (stratifiedSampleMeasure μ m) := fun k _ _ hs ↦
    integrable_pair_ne μ (fun h ↦ (Finset.mem_erase.mp hs).1 (Prod.ext_iff.mp h).2.symm) (hint k)
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s hs ↦ hIt k r s hs]
  have hk_eq : ∀ k : κ, ∫ X, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, hsame (X (k, r), X (k, s))
      ∂stratifiedSampleMeasure μ m = ((m * (m - 1) : ℕ) : ℝ) * ∫ z, hsame z ∂(μ k).prod (μ k) :=
    fun k ↦ by
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s hs ↦ hIt k r s hs]
      have hr : ∀ r : Fin m, ∫ X, ∑ s ∈ Finset.univ.erase r, hsame (X (k, r), X (k, s))
          ∂stratifiedSampleMeasure μ m =
            ((m - 1 : ℕ) : ℝ) * ∫ z, hsame z ∂(μ k).prod (μ k) := fun r ↦ by
        rw [integral_finsetSum _ fun s hs ↦ hIt k r s hs,
          Finset.sum_congr rfl fun s hs ↦ integral_pair_ne μ
            (fun h ↦ (Finset.mem_erase.mp hs).1 (Prod.ext_iff.mp h).2.symm) hhsame]
        simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Fintype.card_fin,
          nsmul_eq_mul]
      simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  simp_rw [hk_eq, ← Finset.mul_sum]
  have hm_ne : ((m * (m - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  have hK_ne : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((Fintype.card κ * m * (m - 1) : ℕ) : ℝ) =
    ((Fintype.card κ : ℕ) : ℝ) * ((m * (m - 1) : ℕ) : ℝ) by push_cast; ring]
  field_simp [hm_ne, hK_ne]

/-- **Exact unbiasedness of `empiricalStratifiedPairwise`** (`2 ≤ Fintype.card κ`, `2 ≤ m`). -/
theorem integral_empiricalStratifiedPairwise_eq (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff) (hhsame : Measurable hsame)
    (hIdiff : ∀ i j : κ, i ≠ j → Integrable hdiff ((μ i).prod (μ j)))
    (hIsame : ∀ k : κ, Integrable hsame ((μ k).prod (μ k))) :
    ∫ X, empiricalStratifiedPairwise hdiff hsame X ∂stratifiedSampleMeasure μ m =
      stratifiedPairwiseMean μ hdiff hsame := by
  simp_rw [empiricalStratifiedPairwise_def, stratifiedPairwiseMean_def]
  rw [integral_add (integrable_empiricalCrossStratumPairwise μ hIdiff)
    (integrable_empiricalWithinStratumPairwise μ hIsame),
    integral_empiricalCrossStratumPairwise_eq μ hκ (by omega) hhdiff hIdiff,
    integral_empiricalWithinStratumPairwise_eq μ (by omega) hm hhsame hIsame]

private lemma integrable_of_osc {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {h : β → ℝ} (hh : Measurable h) {B : ℝ}
    (hosc : ∀ u v : β, |h u - h v| ≤ B) : Integrable h ν := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure ν
  refine Integrable.of_bound hh.aestronglyMeasurable (B + |h u₀|) (ae_of_all ν fun u ↦ ?_)
  rw [Real.norm_eq_abs, show h u = (h u - h u₀) + h u₀ by ring]
  exact (abs_add_le _ _).trans (add_le_add_left (hosc u u₀) _)

/-- Exact unbiasedness of `empiricalStratifiedPairwise` under global oscillation bounds. -/
theorem integral_empiricalStratifiedPairwise_eq_of_abs_sub_le (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff) (hhsame : Measurable hsame)
    {Bdiff Bsame : ℝ} (hBdiff : ∀ u v, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v, |hsame u - hsame v| ≤ Bsame) :
    ∫ X, empiricalStratifiedPairwise hdiff hsame X ∂stratifiedSampleMeasure μ m =
      stratifiedPairwiseMean μ hdiff hsame :=
  integral_empiricalStratifiedPairwise_eq μ hκ hm hhdiff hhsame
    (fun i j _ ↦ integrable_of_osc ((μ i).prod (μ j)) hhdiff hBdiff)
    (fun k ↦ integrable_of_osc ((μ k).prod (μ k)) hhsame hBsame)

end Unbiased

/-! ### 3. Coordinatewise Bounded Differences and McDiarmid Concentration -/

section Concentration

private lemma abs_sum_le_card_mul {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]))

variable {κ α : Type*} [Fintype κ]

/-- **Single-coordinate bounded differences for `empiricalCrossStratumPairwise`.** -/
theorem hasBoundedDifferences_empiricalCrossStratumPairwise (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 1 ≤ m) {hdiff : α × α → ℝ} {Bdiff : ℝ}
    (hBdiff : ∀ u v : α × α, |hdiff u - hdiff v| ≤ Bdiff) :
    HasBoundedDifferences (empiricalCrossStratumPairwise (κ := κ) (m := m) hdiff)
      (fun _ : κ × Fin m ↦ 2 * Bdiff / ((Fintype.card κ : ℝ) * (m : ℝ))) := by
  classical
  rw [hasBoundedDifferences_iff]; rintro ⟨k₀, r₀⟩ X X' hXX'
  simp_rw [empiricalCrossStratumPairwise_def]
  set N : ℝ := ((Fintype.card κ * (Fintype.card κ - 1) * m ^ 2 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) 2))
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  set Δ : κ → κ → Fin m → Fin m → ℝ :=
    fun i j r s ↦ hdiff (X (i, r), X (j, s)) - hdiff (X' (i, r), X' (j, s))
  have hΔ0 : ∀ i j r s, (i, r) ≠ (k₀, r₀) → (j, s) ≠ (k₀, r₀) → Δ i j r s = 0 :=
    fun i j r s hir hjs ↦ by simp only [Δ, hXX' (i, r) hir, hXX' (j, s) hjs, sub_self]
  have hsub_eq : (∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m,
        hdiff (X (i, r), X (j, s))) -
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m,
        hdiff (X' (i, r), X' (j, s)) =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m, Δ i j r s := by
    simp only [Δ, Finset.sum_sub_distrib]
  rw [hsub_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hrow : |∑ j ∈ Finset.univ.erase k₀, ∑ r : Fin m, ∑ s : Fin m, Δ k₀ j r s| ≤
      ((Fintype.card κ - 1 : ℕ) : ℝ) * ((m : ℝ) * Bdiff) := by
    refine (abs_sum_le_card_mul _ (C := (m : ℝ) * Bdiff) fun j hj ↦ ?_).trans_eq
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)])
    rw [Finset.sum_eq_single r₀]
    · exact (abs_sum_le_card_mul _ (C := Bdiff) fun _ _ ↦ hBdiff _ _).trans_eq
        (by simp [Fintype.card_fin])
    · exact fun r _ hrr₀ ↦ Finset.sum_eq_zero fun s _ ↦ hΔ0 k₀ j r s
        (fun h ↦ hrr₀ (Prod.ext_iff.mp h).2)
        (fun h ↦ (Finset.mem_erase.mp hj).1 (Prod.ext_iff.mp h).1)
    · exact fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀
  have hrest : |∑ i ∈ Finset.univ.erase k₀, ∑ j ∈ Finset.univ.erase i,
      ∑ r : Fin m, ∑ s : Fin m, Δ i j r s| ≤
        ((Fintype.card κ - 1 : ℕ) : ℝ) * ((m : ℝ) * Bdiff) := by
    refine (abs_sum_le_card_mul _ (C := (m : ℝ) * Bdiff) fun i hi ↦ ?_).trans_eq
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)])
    have hik₀ : i ≠ k₀ := (Finset.mem_erase.mp hi).1
    rw [Finset.sum_eq_single k₀]
    · refine (abs_sum_le_card_mul _ (C := Bdiff) fun r _ ↦ ?_).trans_eq (by simp [Fintype.card_fin])
      rw [Finset.sum_eq_single r₀]
      · exact hBdiff _ _
      · exact fun s _ hsr₀ ↦ hΔ0 i k₀ r s (fun h ↦ hik₀ (Prod.ext_iff.mp h).1)
          (fun h ↦ hsr₀ (Prod.ext_iff.mp h).2)
      · exact fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀
    · exact fun j _ hjk₀ ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
        hΔ0 i j r s (fun h ↦ hik₀ (Prod.ext_iff.mp h).1) (fun h ↦ hjk₀ (Prod.ext_iff.mp h).1)
    · exact fun hk₀_not ↦ absurd (Finset.mem_erase.mpr ⟨hik₀.symm, Finset.mem_univ k₀⟩) hk₀_not
  have htot : |(∑ j ∈ Finset.univ.erase k₀, ∑ r : Fin m, ∑ s : Fin m, Δ k₀ j r s) +
      ∑ i ∈ Finset.univ.erase k₀, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m, Δ i j r s| ≤
        2 * ((Fintype.card κ - 1 : ℕ) : ℝ) * (m : ℝ) * Bdiff := by
    linarith [abs_add_le (∑ j ∈ Finset.univ.erase k₀, ∑ r : Fin m, ∑ s : Fin m, Δ k₀ j r s)
      (∑ i ∈ Finset.univ.erase k₀, ∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m, Δ i j r s)]
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  have hK_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1_ne : ((Fintype.card κ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show N = (Fintype.card κ : ℝ) * ((Fintype.card κ - 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 by
    dsimp [N]; push_cast; ring]
  field_simp [hK_ne, hK1_ne, hm_ne]

/-- **Single-coordinate bounded differences for `empiricalWithinStratumPairwise`.** -/
theorem hasBoundedDifferences_empiricalWithinStratumPairwise (hκ : 1 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hsame : α × α → ℝ} {Bsame : ℝ}
    (hBsame : ∀ u v : α × α, |hsame u - hsame v| ≤ Bsame) :
    HasBoundedDifferences (empiricalWithinStratumPairwise (κ := κ) (m := m) hsame)
      (fun _ : κ × Fin m ↦ 2 * Bsame / ((Fintype.card κ : ℝ) * (m : ℝ))) := by
  classical
  rw [hasBoundedDifferences_iff]; rintro ⟨k₀, r₀⟩ X X' hXX'
  simp_rw [empiricalWithinStratumPairwise_def]
  set N : ℝ := ((Fintype.card κ * m * (m - 1) : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  set Δ : κ → Fin m → Fin m → ℝ :=
    fun k r s ↦ hsame (X (k, r), X (k, s)) - hsame (X' (k, r), X' (k, s))
  have hΔ0 : ∀ k r s, (k, r) ≠ (k₀, r₀) → (k, s) ≠ (k₀, r₀) → Δ k r s = 0 :=
    fun k r s hkr hks ↦ by simp only [Δ, hXX' (k, r) hkr, hXX' (k, s) hks, sub_self]
  have hsub_eq : (∑ k : κ, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, hsame (X (k, r), X (k, s))) -
      ∑ k : κ, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, hsame (X' (k, r), X' (k, s)) =
      ∑ k : κ, ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, Δ k r s := by
    simp only [Δ, Finset.sum_sub_distrib]
  rw [hsub_eq, Finset.sum_eq_single k₀]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have h1 : |∑ s ∈ Finset.univ.erase r₀, Δ k₀ r₀ s| ≤ ((m - 1 : ℕ) : ℝ) * Bsame :=
      (abs_sum_le_card_mul _ fun _ _ ↦ hBsame _ _).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ r₀), Fintype.card_fin])
    have h2 : |∑ r ∈ Finset.univ.erase r₀, ∑ s ∈ Finset.univ.erase r, Δ k₀ r s| ≤
        ((m - 1 : ℕ) : ℝ) * Bsame := by
      refine (abs_sum_le_card_mul _ (C := Bsame) fun r hr ↦ ?_).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ r₀), Fintype.card_fin])
      have hrr₀ : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      rw [Finset.sum_eq_single r₀]
      · exact hBsame _ _
      · exact fun s _ hsr₀ ↦ hΔ0 k₀ r s (fun h ↦ hrr₀ (Prod.ext_iff.mp h).2)
          (fun h ↦ hsr₀ (Prod.ext_iff.mp h).2)
      · exact fun hr₀_not ↦ absurd (Finset.mem_erase.mpr ⟨hrr₀.symm, Finset.mem_univ r₀⟩) hr₀_not
    have htot : |(∑ s ∈ Finset.univ.erase r₀, Δ k₀ r₀ s) +
        ∑ r ∈ Finset.univ.erase r₀, ∑ s ∈ Finset.univ.erase r, Δ k₀ r s| ≤
          2 * ((m - 1 : ℕ) : ℝ) * Bsame := by
      linarith [abs_add_le (∑ s ∈ Finset.univ.erase r₀, Δ k₀ r₀ s)
        (∑ r ∈ Finset.univ.erase r₀, ∑ s ∈ Finset.univ.erase r, Δ k₀ r s)]
    refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
    have hK_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show N = (Fintype.card κ : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) by dsimp [N]; push_cast; ring]
    field_simp [hK_ne, hm_ne, hm1_ne]
  · exact fun k _ hkk₀ ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
      hΔ0 k r s (fun h ↦ hkk₀ (Prod.ext_iff.mp h).1) (fun h ↦ hkk₀ (Prod.ext_iff.mp h).1)
  · exact fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀

/-- **Single-coordinate bounded differences for `empiricalStratifiedPairwise`.** -/
theorem hasBoundedDifferences_empiricalStratifiedPairwise (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hdiff hsame : α × α → ℝ} {Bdiff Bsame : ℝ}
    (hBdiff : ∀ u v : α × α, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v : α × α, |hsame u - hsame v| ≤ Bsame) :
    HasBoundedDifferences (empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame)
      (fun _ : κ × Fin m ↦ 2 * (Bdiff + Bsame) / ((Fintype.card κ : ℝ) * (m : ℝ))) := by
  rw [show empiricalStratifiedPairwise (κ := κ) (m := m) hdiff hsame = _ from
    funext (empiricalStratifiedPairwise_def hdiff hsame)]
  exact ((hasBoundedDifferences_empiricalCrossStratumPairwise (κ := κ) hκ (by omega) hBdiff).add
    (hasBoundedDifferences_empiricalWithinStratumPairwise (κ := κ) (by omega) hm hBsame)).mono
    fun _ ↦ le_of_eq (by ring)

private lemma sum_sq_sens (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m) (Bdiff Bsame : ℝ) :
    (∑ _p : κ × Fin m, (2 * (Bdiff + Bsame) / ((Fintype.card κ : ℝ) * (m : ℝ))) ^ 2) =
      4 * (Bdiff + Bsame) ^ 2 / ((Fintype.card κ : ℝ) * (m : ℝ)) := by
  have hK_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp [hK_ne, hm_ne]; ring

/-- **Efron–Stein variance bound for `empiricalStratifiedPairwise`.** -/
theorem variance_empiricalStratifiedPairwise_le [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff) (hhsame : Measurable hsame)
    {Bdiff Bsame : ℝ} (hBdiff : ∀ u v, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v, |hsame u - hsame v| ≤ Bsame) :
    Var[empiricalStratifiedPairwise hdiff hsame; stratifiedSampleMeasure μ m] ≤
      (Bdiff + Bsame) ^ 2 / ((Fintype.card κ : ℝ) * (m : ℝ)) := by
  rw [stratifiedSampleMeasure_def]
  refine ((hasBoundedDifferences_empiricalStratifiedPairwise (κ := κ) hκ hm hBdiff
    hBsame).variance_le (fun p : κ × Fin m ↦ μ p.1)
    (measurable_empiricalStratifiedPairwise hhdiff hhsame)).trans_eq ?_
  rw [sum_sq_sens hκ hm]; ring

/-- **Centered sub-Gaussian MGF bound for `empiricalStratifiedPairwise`.** -/
theorem hasSubgaussianMGF_empiricalStratifiedPairwise_sub [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff) (hhsame : Measurable hsame)
    {Bdiff Bsame : ℝ} (hBdiff : ∀ u v, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v, |hsame u - hsame v| ≤ Bsame) :
    HasSubgaussianMGF
      (fun X ↦ empiricalStratifiedPairwise hdiff hsame X - stratifiedPairwiseMean μ hdiff hsame)
      (Real.toNNReal ((Bdiff + Bsame) ^ 2 / ((Fintype.card κ : ℝ) * (m : ℝ))))
      (stratifiedSampleMeasure μ m) := by
  rw [← integral_empiricalStratifiedPairwise_eq_of_abs_sub_le μ hκ hm hhdiff hhsame hBdiff hBsame,
    stratifiedSampleMeasure_def]
  have hbd := hasBoundedDifferences_empiricalStratifiedPairwise (κ := κ) hκ hm hBdiff hBsame
  have hsub := hbd.hasSubgaussianMGF_sub_integral (fun p : κ × Fin m ↦ μ p.1)
    (measurable_empiricalStratifiedPairwise hhdiff hhsame)
  have : Nonempty (κ × Fin m → α) := nonempty_of_isProbabilityMeasure (stratifiedSampleMeasure μ m)
  have hc0 : 0 ≤ 2 * (Bdiff + Bsame) / ((Fintype.card κ : ℝ) * (m : ℝ)) :=
    hbd.nonneg (Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card κ)),
      ⟨0, by omega⟩)
  have hproxy : (∑ _p : κ × Fin m,
      (2 * (Bdiff + Bsame) / ((Fintype.card κ : ℝ) * (m : ℝ))).toNNReal ^ 2 / 4) =
        Real.toNNReal ((Bdiff + Bsame) ^ 2 / ((Fintype.card κ : ℝ) * (m : ℝ))) := by
    ext; push_cast
    rw [Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (by positivity))]
    have hK_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hK_ne, hm_ne]; ring
  rwa [hproxy] at hsub

/-- **Explicit centered exponential moment bound for `empiricalStratifiedPairwise`.** -/
theorem integral_exp_mul_empiricalStratifiedPairwise_sub_le [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff)
    (hhsame : Measurable hsame) {Bdiff Bsame : ℝ} (hBdiff : ∀ u v, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v, |hsame u - hsame v| ≤ Bsame) (t : ℝ) :
    ∫ X, Real.exp (t * (empiricalStratifiedPairwise hdiff hsame X -
        stratifiedPairwiseMean μ hdiff hsame)) ∂stratifiedSampleMeasure μ m ≤
      Real.exp (t ^ 2 * (Bdiff + Bsame) ^ 2 / (2 * ((Fintype.card κ : ℝ) * (m : ℝ)))) := by
  rw [← integral_empiricalStratifiedPairwise_eq_of_abs_sub_le μ hκ hm hhdiff hhsame hBdiff hBsame,
    stratifiedSampleMeasure_def]
  refine ((hasBoundedDifferences_empiricalStratifiedPairwise (κ := κ) hκ hm hBdiff
    hBsame).integral_exp_mul_sub_integral_le (fun p : κ × Fin m ↦ μ p.1)
    (measurable_empiricalStratifiedPairwise hhdiff hhsame) t).trans_eq ?_
  rw [sum_sq_sens hκ hm]; congr 1; ring

/-- **Two-sided McDiarmid tail inequality for `empiricalStratifiedPairwise`.** -/
theorem measureReal_abs_empiricalStratifiedPairwise_sub_ge_le [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff)
    (hhsame : Measurable hsame) {Bdiff Bsame : ℝ} (hBdiff : ∀ u v, |hdiff u - hdiff v| ≤ Bdiff)
    (hBsame : ∀ u v, |hsame u - hsame v| ≤ Bsame) {ε : ℝ} (hε : 0 ≤ ε) :
    (stratifiedSampleMeasure μ m).real
        {X | ε ≤ |empiricalStratifiedPairwise hdiff hsame X -
          stratifiedPairwiseMean μ hdiff hsame|} ≤
      2 * Real.exp (-((Fintype.card κ : ℝ) * (m : ℝ)) * ε ^ 2 / (2 * (Bdiff + Bsame) ^ 2)) := by
  rw [← integral_empiricalStratifiedPairwise_eq_of_abs_sub_le μ hκ hm hhdiff hhsame hBdiff hBsame,
    stratifiedSampleMeasure_def]
  refine ((hasBoundedDifferences_empiricalStratifiedPairwise (κ := κ) hκ hm hBdiff
    hBsame).measureReal_abs_sub_integral_ge_le (fun p : κ × Fin m ↦ μ p.1)
    (measurable_empiricalStratifiedPairwise hhdiff hhsame) hε).trans_eq ?_
  rw [sum_sq_sens hκ hm]; congr 2
  have hK_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hB : Bdiff + Bsame = 0
  · simp [hB]
  · field_simp [hK_ne, hm_ne, hB]; ring

private lemma osc_of_Icc {β : Type*} {h : β → ℝ} {B : ℝ} (hh : ∀ u, h u ∈ Icc 0 B) (u v : β) :
    |h u - h v| ≤ B :=
  abs_sub_le_iff.mpr ⟨by linarith [(hh u).2, (hh v).1], by linarith [(hh v).2, (hh u).1]⟩

/-- **`[0, B]`-range specialization of the two-sided McDiarmid tail bound.** -/
theorem measureReal_abs_empiricalStratifiedPairwise_sub_ge_le_of_mem_Icc [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff)
    (hhsame : Measurable hsame) {B : ℝ} (hIdiff : ∀ u, hdiff u ∈ Icc 0 B)
    (hIsame : ∀ u, hsame u ∈ Icc 0 B) {ε : ℝ} (hε : 0 ≤ ε) :
    (stratifiedSampleMeasure μ m).real
        {X | ε ≤ |empiricalStratifiedPairwise hdiff hsame X -
          stratifiedPairwiseMean μ hdiff hsame|} ≤
      2 * Real.exp (-((Fintype.card κ : ℝ) * (m : ℝ)) * ε ^ 2 / (8 * B ^ 2)) :=
  (measureReal_abs_empiricalStratifiedPairwise_sub_ge_le μ hκ hm hhdiff hhsame
    (osc_of_Icc hIdiff) (osc_of_Icc hIsame) hε).trans_eq (by congr 3; ring)

private lemma compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : P.real B ≤ δ) :
    1 - δ ≤ P.real A := by
  linarith [(probReal_univ (μ := P)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le A B))]

private lemma rad_exp_eq {K m : ℕ} (hK : 2 ≤ K) (hm : 2 ≤ m)
    {B M δ : ℝ} (hB : 0 < B) (hM : 1 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.exp (-((K : ℝ) * (m : ℝ)) *
      (4 * B * √(Real.log (2 * M / δ) / (2 * ((K : ℝ) * (m : ℝ))))) ^ 2 / (8 * B ^ 2)) =
      δ / M := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlog_nn : 0 ≤ Real.log (2 * M / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hKm_pos : 0 < (K : ℝ) * (m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have harg : -((K : ℝ) * (m : ℝ)) *
      (4 * B * √(Real.log (2 * M / δ) / (2 * ((K : ℝ) * (m : ℝ))))) ^ 2 / (8 * B ^ 2) =
      -Real.log (2 * M / δ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
    field_simp [hB.ne', hKm_pos.ne']; ring
  rw [harg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ)]
  field_simp [hδ.ne', hM_pos.ne']

/-- **`(1 - δ)` high-probability confidence bound for `[0, B]`-valued stratified pairwise
estimators.** -/
theorem measureReal_abs_empiricalStratifiedPairwise_sub_le_ge_of_mem_Icc [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {hdiff hsame : α × α → ℝ} (hhdiff : Measurable hdiff)
    (hhsame : Measurable hsame) {B : ℝ} (hB : 0 ≤ B) (hIdiff : ∀ u, hdiff u ∈ Icc 0 B)
    (hIsame : ∀ u, hsame u ∈ Icc 0 B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure μ m).real
      {X | |empiricalStratifiedPairwise hdiff hsame X - stratifiedPairwiseMean μ hdiff hsame| ≤
        4 * B * √(Real.log (2 / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hd0 : hdiff = 0 := funext fun u ↦ le_antisymm (hIdiff u).2 (hIdiff u).1
    have hs0 : hsame = 0 := funext fun u ↦ le_antisymm (hIsame u).2 (hIsame u).1
    have huniv : {X : κ × Fin m → α | |empiricalStratifiedPairwise hdiff hsame X -
        stratifiedPairwiseMean μ hdiff hsame| ≤
          4 * 0 * √(Real.log (2 / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} = univ := by
      ext X; simp [hd0, hs0]
    rw [huniv, probReal_univ]; linarith
  · have hexp := rad_exp_eq hκ hm hB_pos le_rfl hδ hδ1
    simp only [mul_one, div_one] at hexp
    exact compl_ge_one_sub
      (fun X _ ↦ (le_total |empiricalStratifiedPairwise hdiff hsame X -
        stratifiedPairwiseMean μ hdiff hsame| _).elim Or.inl Or.inr)
      ((measureReal_abs_empiricalStratifiedPairwise_sub_ge_le_of_mem_Icc μ hκ hm hhdiff hhsame
        hIdiff hIsame (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans_eq hexp)

end Concentration

end ProbabilityTheory

end
