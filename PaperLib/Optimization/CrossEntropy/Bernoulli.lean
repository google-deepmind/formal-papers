module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Bernoulli Cross-Entropy Optimization, Smoothed Parameter Dynamics, and Elite Slices

Reusable foundations for discrete combinatorial Cross-Entropy optimization under product Bernoulli
sampling on `ι → Bool`:

1. **Product Bernoulli distributions**: `bernoulliProdWeight` with unconditional normalization
   `∑ x, bernoulliProdWeight v x = 1`, marginals, expected Hamming weight, `bernoulliProdMeasure`,
   `PMF.ofFintype` bridge `bernoulliProdPMF`, and KL tensorization via `InformationTheory.binaryKL`
   and `klDiv_pi_eq_sum`.
2. **Weighted elite empirical mean and maximum likelihood**: `eliteWeightSum`, `eliteMean` with
   `[0, 1]` and `(0, 1)` characterizations and exact Hamming-cardinality conservation,
   `IsSupportedProb` boundary support, `bernoulliCoordLogLik_le_self` (equality iff `q = p`),
   exact `binaryKL` / `klDiv` bridges for `bernoulliLogLik`, and unique global maximization on both
   `(0, 1)^ι` and the boundary-inclusive supported unit box.
3. **Smoothed parameter trajectories**: `smoothUpdate`, `smoothTrajectory`, `[0, 1]^ι` invariance,
   `(0, 1)^ι` interior persistence and non-finite-termination for `α < 1`, cardinality
   conservation, geometric contraction toward binary targets, and finite-time `ε`-binary
   convergence.
4. **Order-statistic elite slices vs. threshold level sets**: `eliteSliceIndices`, `eliteLevelSet`,
   slice inclusion in the cutoff level set, and equality under full selection or strict score gap.
5. **Nontrivial `Fin 3` / `Fin 4` witnesses**: interior unique Bernoulli MLE + KL optimality,
   boundary-degenerate `0`/`1` MLE + strict interior persistence (`α = 7 / 10`, `v₀ = 1 / 5`), and
   tie-breaking slice strict inclusion on `Fin 4`.

## Main declarations

- `Optimization.CrossEntropy.bernoulliProdWeight`,
  `Optimization.CrossEntropy.sum_bernoulliProdWeight_eq_one`,
  `Optimization.CrossEntropy.sum_bernoulliProdWeight_ite`,
  `Optimization.CrossEntropy.expectedHammingWeight_bernoulliProdWeight`,
  `Optimization.CrossEntropy.bernoulliProdMeasure`,
  `Optimization.CrossEntropy.klDiv_bernoulliProdMeasure`,
  `Optimization.CrossEntropy.bernoulliProdPMF`.
- `Optimization.CrossEntropy.eliteWeightSum`, `Optimization.CrossEntropy.eliteMean`,
  `Optimization.CrossEntropy.sum_eliteMean_eq_of_card_eq`,
  `Optimization.CrossEntropy.IsSupportedProb`, `Optimization.CrossEntropy.bernoulliCoordLogLik`,
  `Optimization.CrossEntropy.bernoulliWeightedLogLik`, `Optimization.CrossEntropy.bernoulliLogLik`,
  `Optimization.CrossEntropy.bernoulliCoordLogLik_le_self`,
  `Optimization.CrossEntropy.bernoulliWeightedLogLik_eq_sum_coordLogLik`,
  `Optimization.CrossEntropy.bernoulliLogLik_eq_sub_sum_binaryKL`,
  `Optimization.CrossEntropy.isMaxOn_bernoulliLogLik_eliteMean`,
  `Optimization.CrossEntropy.eq_eliteMean_of_isMaxOn_bernoulliLogLik`,
  `Optimization.CrossEntropy.isMaxOn_sum_bernoulliCoordLogLik`,
  `Optimization.CrossEntropy.eq_of_isMaxOn_sum_bernoulliCoordLogLik`.
- `Optimization.CrossEntropy.smoothUpdate`, `Optimization.CrossEntropy.smoothTrajectory`,
  `PaperLib.UnitCommitment.IsUnitBoxVec.smoothUpdate`,
  `Optimization.CrossEntropy.isUnitBoxVec_smoothTrajectory`,
  `Optimization.CrossEntropy.smoothUpdate_mem_Ioo_of_lt_one`,
  `Optimization.CrossEntropy.smoothTrajectory_mem_Ioo_of_lt_one`,
  `Optimization.CrossEntropy.not_isBinaryVec_smoothTrajectory_of_lt_one`,
  `Optimization.CrossEntropy.sum_smoothTrajectory_eq`,
  `Optimization.CrossEntropy.smoothTrajectory_const_binary_dist_eq`,
  `Optimization.CrossEntropy.IsEpsBinary`,
  `Optimization.CrossEntropy.exists_isEpsBinary_smoothTrajectory_const`.
- `Optimization.CrossEntropy.eliteSliceIndices`, `Optimization.CrossEntropy.eliteLevelSet`,
  `Optimization.CrossEntropy.eliteSliceIndices_subset_eliteLevelSet`,
  `Optimization.CrossEntropy.eliteSliceIndices_eq_eliteLevelSet_of_strict`.
- `Optimization.CrossEntropy.witness_interior_bernoulli_mle_fin3`,
  `Optimization.CrossEntropy.witness_boundary_mle_and_interior_persistence`,
  `Optimization.CrossEntropy.witness_tie_breaking_slice_ssubset_fin4`.

## References

* Daijiafan Mao, Jun Tan, Guangyi Liu, Jiankang Wang, *Location Planning of Fast Charging
  Station considering its Impact on the Power Grid Assets*, arXiv:1903.10149 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Optimization.CrossEntropy

/-! ### Product Bernoulli weights, measures, and mass functions -/

section BernoulliProduct

variable {ι : Type*}

/-- Product Bernoulli weight `∏ i, if x i then v i else 1 - v i` on `x : ι → Bool`. -/
def bernoulliProdWeight [Fintype ι] (v : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then v i else 1 - v i

theorem bernoulliProdWeight_def [Fintype ι] (v : ι → ℝ) :
    bernoulliProdWeight v = fun x ↦ ∏ i : ι, if x i then v i else 1 - v i := rfl

@[simp, grind =] lemma bernoulliProdWeight_apply [Fintype ι] (v : ι → ℝ) (x : ι → Bool) :
    bernoulliProdWeight v x = ∏ i : ι, if x i then v i else 1 - v i := rfl

/-- When `v` lies in `[0, 1]^ι`, every product Bernoulli weight is nonnegative. -/
theorem bernoulliProdWeight_nonneg [Fintype ι] {v : ι → ℝ}
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) (x : ι → Bool) :
    0 ≤ bernoulliProdWeight v x := by
  rw [bernoulliProdWeight_apply]
  exact Finset.prod_nonneg fun i _ ↦ by
    have hvi := (PaperLib.UnitCommitment.isUnitBoxVec_iff v).mp hv i
    cases x i <;> simp <;> linarith

/-- When `v` lies in `(0, 1)^ι`, every product Bernoulli weight is strictly positive. -/
theorem bernoulliProdWeight_pos [Fintype ι] {v : ι → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1)
    (x : ι → Bool) : 0 < bernoulliProdWeight v x := by
  rw [bernoulliProdWeight_apply]
  exact Finset.prod_pos fun i _ ↦ by
    have hvi := hv i; cases x i <;> simp <;> linarith [hvi.1, hvi.2]

/-- When `v` lies in `[0, 1]^ι`, every product Bernoulli weight is at most `1`. -/
theorem bernoulliProdWeight_le_one [Fintype ι] {v : ι → ℝ}
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) (x : ι → Bool) :
    bernoulliProdWeight v x ≤ 1 := by
  rw [bernoulliProdWeight_apply]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) fun i _ ↦ ?_ <;>
  · have hvi := (PaperLib.UnitCommitment.isUnitBoxVec_iff v).mp hv i
    cases x i <;> simp <;> linarith

/-- For every `v : ι → ℝ` (without box constraints), the product Bernoulli weights sum to `1`. -/
theorem sum_bernoulliProdWeight_eq_one [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    ∑ x : ι → Bool, bernoulliProdWeight v x = 1 := by
  simp_rw [bernoulliProdWeight_apply]
  rw [← Fintype.prod_sum fun i (b : Bool) ↦ if b then v i else 1 - v i]; simp

/-- Marginal sum of `bernoulliProdWeight v x` over assignments with `x j = true` equals `v j`. -/
theorem sum_bernoulliProdWeight_ite [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (j : ι) :
    ∑ x : ι → Bool, (if x j then bernoulliProdWeight v x else 0) = v j := by
  have hpt (x : ι → Bool) : (if x j then bernoulliProdWeight v x else 0) = ∏ i : ι,
      if i = j then (if x i then v i else 0) else (if x i then v i else 1 - v i) := by
    by_cases hxj : x j = true
    · simp only [hxj, ↓reduceIte, bernoulliProdWeight_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j <;> [subst hij; simp [hij]]
      simp [hxj]
    · have hxj' : x j = false := Bool.eq_false_iff.mpr hxj
      simp only [hxj', Bool.false_eq_true, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hxj'])).symm
  simp_rw [hpt]
  rw [← Fintype.prod_sum fun i (b : Bool) ↦
      if i = j then (if b then v i else 0) else (if b then v i else 1 - v i),
    Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

/-- For every `v : ι → ℝ`, the expected Hamming weight under `bernoulliProdWeight v` is `∑ j, v j`.
-/
theorem expectedHammingWeight_bernoulliProdWeight [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    ∑ x : ι → Bool, bernoulliProdWeight v x * (∑ j : ι, if x j then (1 : ℝ) else 0) =
      ∑ j : ι, v j := by
  calc
    ∑ x : ι → Bool, bernoulliProdWeight v x * (∑ j : ι, if x j then (1 : ℝ) else 0)
        = ∑ x : ι → Bool, ∑ j : ι, if x j then bernoulliProdWeight v x else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ = ∑ j : ι, ∑ x : ι → Bool, if x j then bernoulliProdWeight v x else 0 := Finset.sum_comm
    _ = ∑ j : ι, v j := Finset.sum_congr rfl fun j _ ↦ sum_bernoulliProdWeight_ite v j

/-- Product Bernoulli probability measure on `ι → Bool` with parameters `v : ι → unitInterval`. -/
noncomputable def bernoulliProdMeasure [Fintype ι] (v : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure true false (v i)

theorem bernoulliProdMeasure_def [Fintype ι] (v : ι → unitInterval) :
    bernoulliProdMeasure v = Measure.pi fun i ↦ bernoulliMeasure true false (v i) := rfl

instance instIsProbabilityMeasureBernoulliProdMeasure [Fintype ι] (v : ι → unitInterval) :
    IsProbabilityMeasure (bernoulliProdMeasure v) := by
  rw [bernoulliProdMeasure_def]; infer_instance

/-- Real singleton mass of `bernoulliProdMeasure v` equals `bernoulliProdWeight`. -/
theorem bernoulliProdMeasure_real_singleton [Fintype ι] (v : ι → unitInterval) (x : ι → Bool) :
    (bernoulliProdMeasure v).real {x} = bernoulliProdWeight (fun i ↦ (v i : ℝ)) x := by
  rw [bernoulliProdMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    bernoulliProdWeight_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by cases hxi : x i <;> simp

/-- Product KL tensorization: `klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q) =
∑ i, binaryKL (p i) (q i)`. -/
theorem klDiv_bernoulliProdMeasure [Fintype ι] (p q : ι → unitInterval) :
    klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q) = ∑ i : ι, binaryKL (p i) (q i) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, klDiv_pi_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (binaryKL_def (p i) (q i)).symm

/-- Finiteness characterization for `klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q)`. -/
theorem klDiv_bernoulliProdMeasure_ne_top_iff [Fintype ι] (p q : ι → unitInterval) :
    klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≠ ∞ ↔
      ∀ i : ι, binaryKL (p i) (q i) ≠ ∞ := by
  rw [klDiv_bernoulliProdMeasure, ENNReal.sum_ne_top]; simp

/-- Real-valued tensorization of `klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q)`. -/
theorem toReal_klDiv_bernoulliProdMeasure [Fintype ι] {p q : ι → unitInterval}
    (hfin : ∀ i : ι, binaryKL (p i) (q i) ≠ ∞) :
    (klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q)).toReal =
      ∑ i : ι, (binaryKL (p i) (q i)).toReal := by
  rw [klDiv_bernoulliProdMeasure, ENNReal.toReal_sum fun i _ ↦ hfin i]

/-- Product Bernoulli `PMF` on `ι → Bool` for `v : ι → ℝ` with
`PaperLib.UnitCommitment.IsUnitBoxVec v`. -/
noncomputable def bernoulliProdPMF [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) : PMF (ι → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (bernoulliProdWeight v x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ bernoulliProdWeight_nonneg hv x),
      sum_bernoulliProdWeight_eq_one, ENNReal.ofReal_one])

theorem bernoulliProdPMF_def [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) :
    bernoulliProdPMF v hv = PMF.ofFintype (fun x ↦ ENNReal.ofReal (bernoulliProdWeight v x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ bernoulliProdWeight_nonneg hv x),
        sum_bernoulliProdWeight_eq_one, ENNReal.ofReal_one]) := rfl

@[simp, grind =] lemma bernoulliProdPMF_apply [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) (x : ι → Bool) :
    bernoulliProdPMF v hv x = ENNReal.ofReal (bernoulliProdWeight v x) := by
  simp [bernoulliProdPMF_def]

/-- Real-valued evaluation `(bernoulliProdPMF v hv x).toReal = bernoulliProdWeight v x`. -/
theorem toReal_bernoulliProdPMF [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) (x : ι → Bool) :
    (bernoulliProdPMF v hv x).toReal = bernoulliProdWeight v x := by
  rw [bernoulliProdPMF_apply, ENNReal.toReal_ofReal (bernoulliProdWeight_nonneg hv x)]

/-- The measure associated to `bernoulliProdPMF` agrees with `bernoulliProdMeasure`. -/
theorem toMeasure_bernoulliProdPMF [Fintype ι] [DecidableEq ι] (v : ι → unitInterval) :
    (bernoulliProdPMF (fun i ↦ (v i : ℝ))
      ((PaperLib.UnitCommitment.isUnitBoxVec_iff _).mpr fun i ↦ (v i).property)).toMeasure =
      bernoulliProdMeasure v := by
  refine Measure.ext fun s _ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [← hs_fin.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), bernoulliProdPMF_apply,
    ← bernoulliProdMeasure_real_singleton v x, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (bernoulliProdMeasure v) {x})]

end BernoulliProduct

/-! ### Elite empirical mean, boundary support, and weighted log-likelihood -/

section EliteMeanAndLogLik

variable {ι κ : Type*}

/-- Total sample weight `∑ k, w k`. -/
def eliteWeightSum [Fintype κ] (w : κ → ℝ) : ℝ := ∑ k : κ, w k

theorem eliteWeightSum_def [Fintype κ] (w : κ → ℝ) : eliteWeightSum w = ∑ k : κ, w k := rfl

/-- Nonnegativity of `eliteWeightSum w` under coordinatewise nonnegativity. -/
theorem eliteWeightSum_nonneg [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    0 ≤ eliteWeightSum w := Finset.sum_nonneg fun k _ ↦ hw k

/-- Weighted empirical coordinate mean `(∑ k, w k * if X k j then 1 else 0) / eliteWeightSum w`. -/
noncomputable def eliteMean [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ) (j : ι) : ℝ :=
  (∑ k : κ, w k * if X k j then 1 else 0) / eliteWeightSum w

theorem eliteMean_def [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ) :
    eliteMean X w = fun j ↦ (∑ k : κ, w k * if X k j then 1 else 0) / eliteWeightSum w := rfl

@[simp, grind =] lemma eliteMean_apply [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ) (j : ι) :
    eliteMean X w j = (∑ k : κ, w k * if X k j then 1 else 0) / eliteWeightSum w := rfl

private lemma one_sub_eliteMean_eq [Fintype κ] (X : κ → ι → Bool) {w : κ → ℝ}
    (hw_sum : eliteWeightSum w ≠ 0) (j : ι) :
    1 - eliteMean X w j = (∑ k : κ, w k * if X k j then 0 else 1) / eliteWeightSum w := by
  have hsplit : (∑ k : κ, w k * if X k j then (1 : ℝ) else 0) +
      (∑ k : κ, w k * if X k j then 0 else 1) = eliteWeightSum w := by
    rw [← Finset.sum_add_distrib, eliteWeightSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ by cases X k j <;> simp
  rw [eliteMean_apply]; field_simp [hw_sum]; linarith

private lemma sum_mul_ite_pos_iff [Fintype κ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (p : κ → Bool) :
    0 < (∑ k : κ, w k * if p k then (1 : ℝ) else 0) ↔ ∃ k : κ, 0 < w k ∧ p k = true := by
  refine ⟨fun hsum ↦ ?_, fun ⟨k, hwk, hpk⟩ ↦ Finset.sum_pos'
    (fun m _ ↦ by cases p m <;> simp [hw m]) ⟨k, Finset.mem_univ k, by simp [hpk, hwk]⟩⟩
  have hne : ∃ k ∈ (Finset.univ : Finset κ), 0 < w k * (if p k then (1 : ℝ) else 0) := by
    by_contra hnone; push Not at hnone; linarith [Finset.sum_nonpos fun k hk ↦ hnone k hk]
  obtain ⟨k, _, hk⟩ := hne
  cases hp : p k
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, mul_zero, lt_self_iff_false] at hk
  · simp only [hp, ↓reduceIte, mul_one] at hk; exact ⟨k, hk, hp⟩

/-- Under `0 ≤ w` and `0 < eliteWeightSum w`, every `eliteMean X w j` lies in `[0, 1]`. -/
theorem eliteMean_mem_Icc [Fintype κ] (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_sum : 0 < eliteWeightSum w) (j : ι) : eliteMean X w j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ by cases X k j <;> simp [hw k]) hw_sum.le,
    (div_le_one₀ hw_sum).mpr ?_⟩
  rw [eliteWeightSum_def]; exact Finset.sum_le_sum fun k _ ↦ by cases X k j <;> simp [hw k]

/-- Every `eliteMean X w` lies in `PaperLib.UnitCommitment.IsUnitBoxVec` when `0 ≤ w` and
`0 < eliteWeightSum w`. -/
theorem isUnitBoxVec_eliteMean [Fintype κ] (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_sum : 0 < eliteWeightSum w) : PaperLib.UnitCommitment.IsUnitBoxVec (eliteMean X w) :=
  (PaperLib.UnitCommitment.isUnitBoxVec_iff _).mpr fun j ↦ eliteMean_mem_Icc X hw hw_sum j

/-- Coordinate `eliteMean X w j` lies in `(0, 1)` iff some positively weighted sample has
`X k j = true` and some has `X k j = false`. -/
theorem eliteMean_mem_Ioo_iff [Fintype κ] (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_sum : 0 < eliteWeightSum w) (j : ι) :
    eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1 ↔
      (∃ k : κ, 0 < w k ∧ X k j = true) ∧ (∃ k : κ, 0 < w k ∧ X k j = false) := by
  have hpos : 0 < eliteMean X w j ↔ ∃ k : κ, 0 < w k ∧ X k j = true := by
    rw [eliteMean_apply, div_pos_iff_of_pos_right hw_sum]
    exact sum_mul_ite_pos_iff hw fun k ↦ X k j
  have hlt : eliteMean X w j < 1 ↔ ∃ k : κ, 0 < w k ∧ X k j = false := by
    rw [← sub_pos, one_sub_eliteMean_eq X hw_sum.ne' j, div_pos_iff_of_pos_right hw_sum,
      show (∑ k : κ, w k * if X k j then (0 : ℝ) else 1) =
        ∑ k : κ, w k * if !(X k j) then (1 : ℝ) else 0 from
        Finset.sum_congr rfl fun k _ ↦ by cases X k j <;> rfl]
    simpa [Bool.not_eq_true] using sum_mul_ite_pos_iff hw fun k ↦ !(X k j)
  exact ⟨fun h ↦ ⟨hpos.mp h.1, hlt.mp h.2⟩, fun h ↦ ⟨hpos.mpr h.1, hlt.mpr h.2⟩⟩

/-- Exact cardinality conservation: if `eliteWeightSum w ≠ 0` and every active sample has
filter-cardinality `m`, then `∑ j, eliteMean X w j = m`. -/
theorem sum_eliteMean_eq_of_card_eq [Fintype ι] [Fintype κ] {X : κ → ι → Bool} {w : κ → ℝ}
    (hw_sum : eliteWeightSum w ≠ 0) {m : ℕ}
    (hcard : ∀ k : κ, w k ≠ 0 → (Finset.univ.filter fun j : ι ↦ X k j = true).card = m) :
    ∑ j : ι, eliteMean X w j = (m : ℝ) := by
  simp_rw [eliteMean_apply, ← Finset.sum_div]; rw [Finset.sum_comm]
  have hinner : ∑ k : κ, ∑ j : ι, w k * (if X k j then (1 : ℝ) else 0) =
      (m : ℝ) * eliteWeightSum w := by
    calc
      ∑ k : κ, ∑ j : ι, w k * (if X k j then (1 : ℝ) else 0)
          = ∑ k : κ, w k * ∑ j : ι, (if X k j then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : κ, w k * (m : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
            by_cases hwk : w k = 0
            · simp [hwk]
            · rw [show (∑ j : ι, if X k j then (1 : ℝ) else 0) = (m : ℝ) by
                simpa [Finset.sum_boole] using congrArg (Nat.cast : ℕ → ℝ) (hcard k hwk)]
      _ = (m : ℝ) * eliteWeightSum w := by rw [← Finset.sum_mul, mul_comm, eliteWeightSum_def]
  rw [hinner, mul_div_cancel_right₀ _ hw_sum]

/-- Boundary support condition: `q > 0` whenever `p > 0` and `q < 1` whenever `p < 1`. -/
def IsSupportedProb (p q : ℝ) : Prop := (0 < p → 0 < q) ∧ (p < 1 → q < 1)

theorem isSupportedProb_def (p q : ℝ) :
    IsSupportedProb p q = ((0 < p → 0 < q) ∧ (p < 1 → q < 1)) := rfl

@[simp, grind =] lemma isSupportedProb_iff (p q : ℝ) :
    IsSupportedProb p q ↔ (0 < p → 0 < q) ∧ (p < 1 → q < 1) := Iff.rfl

lemma isSupportedProb_self (p : ℝ) : IsSupportedProb p p := ⟨id, id⟩

lemma isSupportedProb_of_mem_Ioo (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsSupportedProb p q := ⟨fun _ ↦ hq.1, fun _ ↦ hq.2⟩

/-- Scalar Bernoulli coordinate log-likelihood `p * Real.log q + (1 - p) * Real.log (1 - q)`. -/
noncomputable def bernoulliCoordLogLik (p q : ℝ) : ℝ :=
  p * Real.log q + (1 - p) * Real.log (1 - q)

theorem bernoulliCoordLogLik_def (p q : ℝ) :
    bernoulliCoordLogLik p q = p * Real.log q + (1 - p) * Real.log (1 - q) := rfl

@[simp] lemma bernoulliCoordLogLik_zero_left (q : ℝ) :
    bernoulliCoordLogLik 0 q = Real.log (1 - q) := by simp [bernoulliCoordLogLik_def]

@[simp] lemma bernoulliCoordLogLik_one_left (q : ℝ) :
    bernoulliCoordLogLik 1 q = Real.log q := by simp [bernoulliCoordLogLik_def]

/-- Unnormalized weighted log-likelihood `∑ k, w k * Real.log (bernoulliProdWeight v (X k))`. -/
noncomputable def bernoulliWeightedLogLik [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    (w : κ → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ k : κ, w k * Real.log (bernoulliProdWeight v (X k))

theorem bernoulliWeightedLogLik_def [Fintype ι] [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ)
    (v : ι → ℝ) :
    bernoulliWeightedLogLik X w v = ∑ k : κ, w k * Real.log (bernoulliProdWeight v (X k)) := rfl

/-- Sample-averaged weighted log-likelihood divided by `Fintype.card κ`. -/
noncomputable def bernoulliLogLik [Fintype ι] [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ)
    (v : ι → ℝ) : ℝ :=
  (∑ k : κ, w k * Real.log (bernoulliProdWeight v (X k))) / (Fintype.card κ : ℝ)

theorem bernoulliLogLik_def [Fintype ι] [Fintype κ] (X : κ → ι → Bool) (w : κ → ℝ) (v : ι → ℝ) :
    bernoulliLogLik X w v =
      (∑ k : κ, w k * Real.log (bernoulliProdWeight v (X k))) / (Fintype.card κ : ℝ) := rfl

theorem bernoulliLogLik_eq_bernoulliWeightedLogLik_div [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    (w : κ → ℝ) (v : ι → ℝ) :
    bernoulliLogLik X w v = bernoulliWeightedLogLik X w v / (Fintype.card κ : ℝ) := rfl

private lemma binaryKL_eq_ofReal_sub_bernoulliCoordLogLik {p q : unitInterval}
    (hsupp : IsSupportedProb (p : ℝ) (q : ℝ)) :
    binaryKL p q =
      ENNReal.ofReal
        (bernoulliCoordLogLik (p : ℝ) (p : ℝ) - bernoulliCoordLogLik (p : ℝ) (q : ℝ)) := by
  rcases p.property.1.eq_or_lt with hp0 | hp0
  · have hpz : p = 0 := Subtype.ext hp0.symm; subst hpz
    rw [binaryKL_zero_left ((isSupportedProb_iff 0 q).mp hsupp |>.2 zero_lt_one)]
    simp [bernoulliCoordLogLik_def]
  rcases p.property.2.eq_or_lt with hp1 | hp1
  · have hpo : p = 1 := Subtype.ext hp1; subst hpo
    rw [binaryKL_one_left ((isSupportedProb_iff 1 q).mp hsupp |>.1 zero_lt_one)]
    simp [bernoulliCoordLogLik_def]
  have hq0 : 0 < (q : ℝ) := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.1 hp0
  have hq1 : (q : ℝ) < 1 := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.2 hp1
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1, Real.log_div hp0.ne' hq0.ne',
    Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq1).ne',
    bernoulliCoordLogLik_def, bernoulliCoordLogLik_def]
  congr 1; ring

/-- Exact identity relating `binaryKL` and `bernoulliCoordLogLik` for supported parameters. -/
theorem toReal_binaryKL_eq_sub_bernoulliCoordLogLik {p q : unitInterval}
    (hsupp : IsSupportedProb (p : ℝ) (q : ℝ)) :
    (binaryKL p q).toReal =
      bernoulliCoordLogLik (p : ℝ) (p : ℝ) - bernoulliCoordLogLik (p : ℝ) (q : ℝ) := by
  have hge : 0 ≤ bernoulliCoordLogLik (p : ℝ) (p : ℝ) - bernoulliCoordLogLik (p : ℝ) (q : ℝ) := by
    rcases p.property.1.eq_or_lt with hp0 | hp0
    · have hq1 : (q : ℝ) < 1 := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.2 (by linarith)
      rw [← hp0]; simp only [bernoulliCoordLogLik_zero_left, sub_zero, Real.log_one, zero_sub,
        neg_nonneg]
      exact Real.log_nonpos (sub_pos.mpr hq1).le (by linarith [q.property.1])
    rcases p.property.2.eq_or_lt with hp1 | hp1
    · have hq0 : 0 < (q : ℝ) := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.1 (by linarith)
      rw [hp1]; simp only [bernoulliCoordLogLik_one_left, Real.log_one, zero_sub, neg_nonneg]
      exact Real.log_nonpos hq0.le q.property.2
    have hq0 : 0 < (q : ℝ) := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.1 hp0
    have hq1 : (q : ℝ) < 1 := (isSupportedProb_iff (p : ℝ) q).mp hsupp |>.2 hp1
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    have h1 : (p : ℝ) * Real.log ((q : ℝ) / p) ≤ q - p := by
      simpa [mul_sub, mul_div_cancel₀ _ hp0.ne'] using
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)) hp0.le
    have h2 : (1 - (p : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 - p)) ≤ (1 - q) - (1 - p) := by
      simpa [mul_sub, mul_div_cancel₀ _ h1p.ne'] using
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1q h1p)) h1p.le
    rw [Real.log_div hq0.ne' hp0.ne'] at h1; rw [Real.log_div h1q.ne' h1p.ne'] at h2
    rw [bernoulliCoordLogLik_def, bernoulliCoordLogLik_def]; linarith
  rw [binaryKL_eq_ofReal_sub_bernoulliCoordLogLik hsupp, ENNReal.toReal_ofReal hge]

/-- **Scalar Bernoulli MLE inequality**: for `p, q ∈ [0, 1]` satisfying `IsSupportedProb p q`,
`bernoulliCoordLogLik p q ≤ bernoulliCoordLogLik p p`. -/
theorem bernoulliCoordLogLik_le_self {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hsupp : IsSupportedProb p q) :
    bernoulliCoordLogLik p q ≤ bernoulliCoordLogLik p p := by
  have h := toReal_binaryKL_eq_sub_bernoulliCoordLogLik (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hsupp
  linarith [ENNReal.toReal_nonneg (a := binaryKL ⟨p, hp⟩ ⟨q, hq⟩)]

/-- **Strict equality characterization** for `bernoulliCoordLogLik_le_self`: equality holds iff
`q = p`. -/
theorem bernoulliCoordLogLik_eq_self_iff {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hsupp : IsSupportedProb p q) :
    bernoulliCoordLogLik p q = bernoulliCoordLogLik p p ↔ q = p := by
  have hne : binaryKL ⟨p, hp⟩ ⟨q, hq⟩ ≠ ∞ := by
    rw [binaryKL_eq_ofReal_sub_bernoulliCoordLogLik hsupp]; exact ENNReal.ofReal_ne_top
  have hkl := toReal_binaryKL_eq_sub_bernoulliCoordLogLik (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hsupp
  rw [eq_comm, ← sub_eq_zero]; dsimp only at hkl
  rw [← hkl, ENNReal.toReal_eq_zero_iff, or_iff_left hne, binaryKL_eq_zero_iff]
  exact ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩

private lemma bernoulliWeightedLogLik_eq_sum_coordLogLik_aux [Fintype ι] [Fintype κ]
    (X : κ → ι → Bool) {w : κ → ℝ} (hw_sum : eliteWeightSum w ≠ 0) {v : ι → ℝ}
    (hactive : ∀ k : κ, w k ≠ 0 → ∀ j : ι, 0 < if X k j then v j else 1 - v j) :
    bernoulliWeightedLogLik X w v =
      eliteWeightSum w * ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) := by
  have hlog (k : κ) (hwk : w k ≠ 0) : Real.log (bernoulliProdWeight v (X k)) =
      ∑ j : ι, ((if X k j then (1 : ℝ) else 0) * Real.log (v j) +
        (if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) := by
    rw [bernoulliProdWeight_apply, Real.log_prod fun j _ ↦ (hactive k hwk j).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by cases X k j <;> simp
  have hterm : bernoulliWeightedLogLik X w v =
      ∑ j : ι, ((∑ k : κ, w k * if X k j then (1 : ℝ) else 0) * Real.log (v j) +
        (∑ k : κ, w k * if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) := by
    calc
      bernoulliWeightedLogLik X w v
          = ∑ k : κ, w k * ∑ j : ι, ((if X k j then (1 : ℝ) else 0) * Real.log (v j) +
              (if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              by_cases hwk : w k = 0 <;> [simp [hwk]; rw [hlog k hwk]]
      _ = ∑ k : κ, ∑ j : ι, (w k * (if X k j then (1 : ℝ) else 0) * Real.log (v j) +
            w k * (if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : ι, ∑ k : κ, (w k * (if X k j then (1 : ℝ) else 0) * Real.log (v j) +
            w k * (if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) := Finset.sum_comm
      _ = ∑ j : ι, ((∑ k : κ, w k * if X k j then (1 : ℝ) else 0) * Real.log (v j) +
            (∑ k : κ, w k * if X k j then (0 : ℝ) else 1) * Real.log (1 - v j)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [hterm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ∑ k : κ, w k * (if X k j then (1 : ℝ) else 0) = eliteWeightSum w * eliteMean X w j by
      rw [eliteMean_apply, mul_div_cancel₀ _ hw_sum],
    show ∑ k : κ, w k * (if X k j then (0 : ℝ) else 1) =
      eliteWeightSum w * (1 - eliteMean X w j) by
      rw [one_sub_eliteMean_eq X hw_sum j, mul_div_cancel₀ _ hw_sum],
    bernoulliCoordLogLik_def]; ring

/-- **Empirical-mean coordinate decomposition** of `bernoulliWeightedLogLik` on `(0, 1)^ι`. -/
theorem bernoulliWeightedLogLik_eq_sum_coordLogLik [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw_sum : eliteWeightSum w ≠ 0) {v : ι → ℝ}
    (hv : ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliWeightedLogLik X w v =
      eliteWeightSum w * ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) :=
  bernoulliWeightedLogLik_eq_sum_coordLogLik_aux X hw_sum fun k _ j ↦ by
    have hvj := hv j; cases X k j <;> simp <;> linarith [hvj.1, hvj.2]

/-- **Boundary-inclusive coordinate decomposition** of `bernoulliWeightedLogLik`. -/
theorem bernoulliWeightedLogLik_eq_sum_coordLogLik_of_supported [Fintype ι] [Fintype κ]
    (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w)
    {v : ι → ℝ} (hsupp : ∀ j : ι, IsSupportedProb (eliteMean X w j) (v j)) :
    bernoulliWeightedLogLik X w v =
      eliteWeightSum w * ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) := by
  refine bernoulliWeightedLogLik_eq_sum_coordLogLik_aux X hw_sum.ne' fun k hwk j ↦ ?_
  have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hwk)
  cases hX : X k j
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]
    refine (isSupportedProb_iff _ _).mp (hsupp j) |>.2 ?_
    rw [← sub_pos, one_sub_eliteMean_eq X hw_sum.ne' j, div_pos_iff_of_pos_right hw_sum]
    exact Finset.sum_pos' (fun m _ ↦ by cases X m j <;> simp [hw m])
      ⟨k, Finset.mem_univ k, by simp [hX, hwk_pos]⟩
  · simp only [↓reduceIte]
    refine (isSupportedProb_iff _ _).mp (hsupp j) |>.1 ?_
    rw [eliteMean_apply, div_pos_iff_of_pos_right hw_sum]
    exact Finset.sum_pos' (fun m _ ↦ by cases X m j <;> simp [hw m])
      ⟨k, Finset.mem_univ k, by simp [hX, hwk_pos]⟩

/-- **Empirical-mean coordinate decomposition** of `bernoulliLogLik` on `(0, 1)^ι`. -/
theorem bernoulliLogLik_eq_sum_coordLogLik [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw_sum : eliteWeightSum w ≠ 0) {v : ι → ℝ}
    (hv : ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliLogLik X w v =
      (eliteWeightSum w / (Fintype.card κ : ℝ)) *
        ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) := by
  rw [bernoulliLogLik_eq_bernoulliWeightedLogLik_div,
    bernoulliWeightedLogLik_eq_sum_coordLogLik X hw_sum hv]; ring

/-- **Boundary-inclusive coordinate decomposition** of `bernoulliLogLik`. -/
theorem bernoulliLogLik_eq_sum_coordLogLik_of_supported [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w) {v : ι → ℝ}
    (hsupp : ∀ j : ι, IsSupportedProb (eliteMean X w j) (v j)) :
    bernoulliLogLik X w v =
      (eliteWeightSum w / (Fintype.card κ : ℝ)) *
        ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) := by
  rw [bernoulliLogLik_eq_bernoulliWeightedLogLik_div,
    bernoulliWeightedLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum hsupp]; ring

/-- **Binary-KL identity for `bernoulliLogLik`** on `(0, 1)^ι`. -/
theorem bernoulliLogLik_eq_sub_sum_binaryKL [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w) {v : ι → ℝ}
    (hv : ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1) :
    let p : ι → unitInterval := fun j ↦ ⟨eliteMean X w j, eliteMean_mem_Icc X hw hw_sum j⟩
    let q : ι → unitInterval := fun j ↦ ⟨v j, (hv j).1.le, (hv j).2.le⟩
    bernoulliLogLik X w v =
      (eliteWeightSum w / (Fintype.card κ : ℝ)) *
        ((∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (eliteMean X w j)) -
          ∑ j : ι, (binaryKL (p j) (q j)).toReal) := by
  intro p q
  have hsum : ∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (v j) =
      (∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (eliteMean X w j)) -
        ∑ j : ι, (binaryKL (p j) (q j)).toReal := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkl := toReal_binaryKL_eq_sub_bernoulliCoordLogLik (p := p j) (q := q j)
      (isSupportedProb_of_mem_Ioo (eliteMean X w j) (hv j))
    dsimp only [p, q] at hkl; linarith
  rw [bernoulliLogLik_eq_sum_coordLogLik X hw_sum.ne' hv, hsum]

/-- **Product-KL identity for `bernoulliLogLik`** on `(0, 1)^ι`. -/
theorem bernoulliLogLik_eq_sub_toReal_klDiv [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w) {v : ι → ℝ}
    (hv : ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1) :
    let p : ι → unitInterval := fun j ↦ ⟨eliteMean X w j, eliteMean_mem_Icc X hw hw_sum j⟩
    let q : ι → unitInterval := fun j ↦ ⟨v j, (hv j).1.le, (hv j).2.le⟩
    bernoulliLogLik X w v =
      (eliteWeightSum w / (Fintype.card κ : ℝ)) *
        ((∑ j : ι, bernoulliCoordLogLik (eliteMean X w j) (eliteMean X w j)) -
          (klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q)).toReal) := by
  intro p q
  rw [toReal_klDiv_bernoulliProdMeasure fun j ↦ binaryKL_ne_top_of_pos_of_lt_one (p j) (hv j).1
    (hv j).2]
  exact bernoulliLogLik_eq_sub_sum_binaryKL X hw hw_sum hv

/-- **Log-likelihood gap as exact product KL divergence** on `(0, 1)^ι`. -/
theorem bernoulliLogLik_sub_eq_toReal_klDiv [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w) {v : ι → ℝ}
    (hv : ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1) :
    let p : ι → unitInterval := fun j ↦ ⟨eliteMean X w j, eliteMean_mem_Icc X hw hw_sum j⟩
    let q : ι → unitInterval := fun j ↦ ⟨v j, (hv j).1.le, (hv j).2.le⟩
    bernoulliLogLik X w (eliteMean X w) - bernoulliLogLik X w v =
      (eliteWeightSum w / (Fintype.card κ : ℝ)) *
        (klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q)).toReal := by
  intro p q
  rw [bernoulliLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum
      fun j ↦ isSupportedProb_self (eliteMean X w j),
    bernoulliLogLik_eq_sub_toReal_klDiv X hw hw_sum hv]
  ring

/-- **Boundary-inclusive coordinate log-likelihood maximality** for any `p` in `[0, 1]^ι`. -/
theorem isMaxOn_sum_bernoulliCoordLogLik [Fintype ι] {p : ι → ℝ}
    (hp : PaperLib.UnitCommitment.IsUnitBoxVec p) :
    IsMaxOn (fun v : ι → ℝ ↦ ∑ j : ι, bernoulliCoordLogLik (p j) (v j))
      {v : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec v ∧
        ∀ j : ι, IsSupportedProb (p j) (v j)} p :=
  fun _ ⟨hv, hsupp⟩ ↦ Finset.sum_le_sum fun j _ ↦ bernoulliCoordLogLik_le_self
    ((PaperLib.UnitCommitment.isUnitBoxVec_iff p).mp hp j)
    ((PaperLib.UnitCommitment.isUnitBoxVec_iff _).mp hv j) (hsupp j)

/-- **Boundary-inclusive uniqueness** of the coordinate log-likelihood maximizer. -/
theorem eq_of_isMaxOn_sum_bernoulliCoordLogLik [Fintype ι] {p v : ι → ℝ}
    (hp : PaperLib.UnitCommitment.IsUnitBoxVec p)
    (hv : v ∈ {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
      ∀ j : ι, IsSupportedProb (p j) (u j)})
    (hmax : IsMaxOn (fun u : ι → ℝ ↦ ∑ j : ι, bernoulliCoordLogLik (p j) (u j))
      {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
        ∀ j : ι, IsSupportedProb (p j) (u j)} v) :
    v = p := by
  have hp_mem : p ∈ {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
      ∀ j : ι, IsSupportedProb (p j) (u j)} := ⟨hp, fun j ↦ isSupportedProb_self (p j)⟩
  have hle : ∀ j ∈ (Finset.univ : Finset ι),
      bernoulliCoordLogLik (p j) (v j) ≤ bernoulliCoordLogLik (p j) (p j) := fun j _ ↦
    bernoulliCoordLogLik_le_self ((PaperLib.UnitCommitment.isUnitBoxVec_iff p).mp hp j)
      ((PaperLib.UnitCommitment.isUnitBoxVec_iff v).mp hv.1 j) (hv.2 j)
  have hsum_eq : ∑ j : ι, bernoulliCoordLogLik (p j) (v j) =
      ∑ j : ι, bernoulliCoordLogLik (p j) (p j) :=
    le_antisymm (Finset.sum_le_sum hle) (hmax hp_mem)
  have hterm_eq : ∀ j ∈ (Finset.univ : Finset ι),
      bernoulliCoordLogLik (p j) (v j) = bernoulliCoordLogLik (p j) (p j) := by
    by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀, hne⟩ := hnot
    linarith [Finset.sum_lt_sum hle ⟨j₀, hj₀, lt_of_le_of_ne (hle j₀ hj₀) hne⟩]
  ext j
  exact (bernoulliCoordLogLik_eq_self_iff ((PaperLib.UnitCommitment.isUnitBoxVec_iff p).mp hp j)
    ((PaperLib.UnitCommitment.isUnitBoxVec_iff v).mp hv.1 j) (hv.2 j)).mp
      (hterm_eq j (Finset.mem_univ j))

/-- **Boundary-inclusive global maximality** of `eliteMean X w` for `bernoulliLogLik X w`. -/
theorem isMaxOn_bernoulliLogLik_eliteMean_supported [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w) :
    IsMaxOn (bernoulliLogLik X w)
      {v : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec v ∧
        ∀ j : ι, IsSupportedProb (eliteMean X w j) (v j)}
      (eliteMean X w) := fun v ⟨hv, hsupp⟩ ↦ by
  change bernoulliLogLik X w v ≤ bernoulliLogLik X w (eliteMean X w)
  rw [bernoulliLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum hsupp,
    bernoulliLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum fun j ↦ isSupportedProb_self _]
  exact mul_le_mul_of_nonneg_left
    (isMaxOn_sum_bernoulliCoordLogLik (isUnitBoxVec_eliteMean X hw hw_sum) ⟨hv, hsupp⟩)
    (div_nonneg hw_sum.le (Nat.cast_nonneg _))

/-- **Boundary-inclusive uniqueness** of the global maximizer of `bernoulliLogLik X w` when
`0 < Fintype.card κ`. -/
theorem eq_eliteMean_of_isMaxOn_bernoulliLogLik_supported [Fintype ι] [Fintype κ]
    (hκ : 0 < Fintype.card κ) (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_sum : 0 < eliteWeightSum w) {v : ι → ℝ}
    (hv : v ∈ {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
      ∀ j : ι, IsSupportedProb (eliteMean X w j) (u j)})
    (hmax : IsMaxOn (bernoulliLogLik X w)
      {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
        ∀ j : ι, IsSupportedProb (eliteMean X w j) (u j)} v) :
    v = eliteMean X w := by
  refine eq_of_isMaxOn_sum_bernoulliCoordLogLik (isUnitBoxVec_eliteMean X hw hw_sum) hv
    fun u hu ↦ ?_
  have hle : bernoulliLogLik X w u ≤ bernoulliLogLik X w v := hmax hu
  rw [bernoulliLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum hu.2,
    bernoulliLogLik_eq_sum_coordLogLik_of_supported X hw hw_sum hv.2] at hle
  exact le_of_mul_le_mul_left hle (div_pos hw_sum (Nat.cast_pos.mpr hκ))

/-- **Global maximality** of `eliteMean X w` for `bernoulliWeightedLogLik X w` over `(0, 1)^ι`.
-/
theorem isMaxOn_bernoulliWeightedLogLik_eliteMean [Fintype ι] [Fintype κ] (X : κ → ι → Bool)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w)
    (hint : ∀ j : ι, eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (bernoulliWeightedLogLik X w) {v : ι → ℝ | ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1}
      (eliteMean X w) := fun v hv ↦ by
  change bernoulliWeightedLogLik X w v ≤ bernoulliWeightedLogLik X w (eliteMean X w)
  rw [bernoulliWeightedLogLik_eq_sum_coordLogLik X hw_sum.ne' hv,
    bernoulliWeightedLogLik_eq_sum_coordLogLik X hw_sum.ne' hint]
  exact mul_le_mul_of_nonneg_left (isMaxOn_sum_bernoulliCoordLogLik
    (isUnitBoxVec_eliteMean X hw hw_sum)
    ⟨(PaperLib.UnitCommitment.isUnitBoxVec_iff _).mpr fun j ↦ ⟨(hv j).1.le, (hv j).2.le⟩,
      fun j ↦ isSupportedProb_of_mem_Ioo _ (hv j)⟩) hw_sum.le

/-- **Uniqueness** of the global maximizer of `bernoulliWeightedLogLik X w` over `(0, 1)^ι`. -/
theorem eq_eliteMean_of_isMaxOn_bernoulliWeightedLogLik [Fintype ι] [Fintype κ]
    (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w)
    (hint : ∀ j : ι, eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1)
    {v : ι → ℝ} (hv : v ∈ {u : ι → ℝ | ∀ j : ι, u j ∈ Set.Ioo (0 : ℝ) 1})
    (hmax : IsMaxOn (bernoulliWeightedLogLik X w)
      {u : ι → ℝ | ∀ j : ι, u j ∈ Set.Ioo (0 : ℝ) 1} v) :
    v = eliteMean X w := by
  have hv_supp : v ∈ {u : ι → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
      ∀ j : ι, IsSupportedProb (eliteMean X w j) (u j)} :=
    ⟨(PaperLib.UnitCommitment.isUnitBoxVec_iff _).mpr fun j ↦ ⟨(hv j).1.le, (hv j).2.le⟩,
      fun j ↦ isSupportedProb_of_mem_Ioo _ (hv j)⟩
  refine eq_of_isMaxOn_sum_bernoulliCoordLogLik (isUnitBoxVec_eliteMean X hw hw_sum) hv_supp
    fun u hu ↦ ?_
  have hmax_p : bernoulliWeightedLogLik X w (eliteMean X w) ≤ bernoulliWeightedLogLik X w v :=
    hmax hint
  rw [bernoulliWeightedLogLik_eq_sum_coordLogLik X hw_sum.ne' hint,
    bernoulliWeightedLogLik_eq_sum_coordLogLik X hw_sum.ne' hv] at hmax_p
  exact (isMaxOn_sum_bernoulliCoordLogLik (isUnitBoxVec_eliteMean X hw hw_sum) hu).trans
    (le_of_mul_le_mul_left hmax_p hw_sum)

/-- **Interior Bernoulli MLE optimality** on `(0, 1)^ι` when `0 < Fintype.card κ`. -/
theorem isMaxOn_bernoulliLogLik_eliteMean [Fintype ι] [Fintype κ] (hκ : 0 < Fintype.card κ)
    (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w)
    (hint : ∀ j : ι, eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (bernoulliLogLik X w) {v : ι → ℝ | ∀ j : ι, v j ∈ Set.Ioo (0 : ℝ) 1}
      (eliteMean X w) := fun v hv ↦ by
  change bernoulliLogLik X w v ≤ bernoulliLogLik X w (eliteMean X w)
  rw [bernoulliLogLik_eq_bernoulliWeightedLogLik_div,
    bernoulliLogLik_eq_bernoulliWeightedLogLik_div]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hκ)).mpr
    (isMaxOn_bernoulliWeightedLogLik_eliteMean X hw hw_sum hint hv)

/-- **Interior Bernoulli MLE uniqueness** on `(0, 1)^ι` when `0 < Fintype.card κ`. -/
theorem eq_eliteMean_of_isMaxOn_bernoulliLogLik [Fintype ι] [Fintype κ] (hκ : 0 < Fintype.card κ)
    (X : κ → ι → Bool) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : 0 < eliteWeightSum w)
    (hint : ∀ j : ι, eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1)
    {v : ι → ℝ} (hv : v ∈ {u : ι → ℝ | ∀ j : ι, u j ∈ Set.Ioo (0 : ℝ) 1})
    (hmax : IsMaxOn (bernoulliLogLik X w) {u : ι → ℝ | ∀ j : ι, u j ∈ Set.Ioo (0 : ℝ) 1} v) :
    v = eliteMean X w := by
  refine eq_eliteMean_of_isMaxOn_bernoulliWeightedLogLik X hw hw_sum hint hv fun u hu ↦ ?_
  have hle : bernoulliLogLik X w u ≤ bernoulliLogLik X w v := hmax hu
  rw [bernoulliLogLik_eq_bernoulliWeightedLogLik_div,
    bernoulliLogLik_eq_bernoulliWeightedLogLik_div] at hle
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hκ)).mp hle

end EliteMeanAndLogLik

/-! ### Smoothed updates, box/interior invariants, and convergence -/

section SmoothedUpdates

variable {ι : Type*}

/-- Smoothed Cross-Entropy parameter update `α * vElite + (1 - α) * vPrev`. -/
def smoothUpdate (α : ℝ) (vElite vPrev : ι → ℝ) : ι → ℝ :=
  fun j ↦ α * vElite j + (1 - α) * vPrev j

theorem smoothUpdate_def (α : ℝ) (vElite vPrev : ι → ℝ) :
    smoothUpdate α vElite vPrev = fun j ↦ α * vElite j + (1 - α) * vPrev j := rfl

@[simp, grind =] lemma smoothUpdate_apply (α : ℝ) (vElite vPrev : ι → ℝ) (j : ι) :
    smoothUpdate α vElite vPrev j = α * vElite j + (1 - α) * vPrev j := rfl

@[simp] lemma smoothUpdate_zero (vElite vPrev : ι → ℝ) : smoothUpdate 0 vElite vPrev = vPrev := by
  ext j; simp

@[simp] lemma smoothUpdate_one (vElite vPrev : ι → ℝ) : smoothUpdate 1 vElite vPrev = vElite := by
  ext j; simp

/-- Iterated smoothed parameter trajectory starting at `v₀` with elite mean sequence `vElite`. -/
def smoothTrajectory (α : ℝ) (v₀ : ι → ℝ) (vElite : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => v₀
  | n + 1 => smoothUpdate α (vElite n) (smoothTrajectory α v₀ vElite n)

@[simp, grind =] lemma smoothTrajectory_zero (α : ℝ) (v₀ : ι → ℝ) (vElite : ℕ → ι → ℝ) :
    smoothTrajectory α v₀ vElite 0 = v₀ := rfl

@[simp, grind =] lemma smoothTrajectory_succ (α : ℝ) (v₀ : ι → ℝ) (vElite : ℕ → ι → ℝ) (n : ℕ) :
    smoothTrajectory α v₀ vElite (n + 1) =
      smoothUpdate α (vElite n) (smoothTrajectory α v₀ vElite n) := rfl

end SmoothedUpdates

end Optimization.CrossEntropy

namespace PaperLib.UnitCommitment

/-- Unit-box `[0, 1]^ι` invariance under `Optimization.CrossEntropy.smoothUpdate` for
`α ∈ [0, 1]`. -/
theorem IsUnitBoxVec.smoothUpdate {ι : Type*} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {vElite vPrev : ι → ℝ} (he : IsUnitBoxVec vElite) (hp : IsUnitBoxVec vPrev) :
    IsUnitBoxVec (Optimization.CrossEntropy.smoothUpdate α vElite vPrev) := by
  rw [isUnitBoxVec_iff] at he hp ⊢; intro j
  rw [Optimization.CrossEntropy.smoothUpdate_apply]
  exact ⟨by nlinarith [he j, hp j, hα.1, hα.2], by nlinarith [he j, hp j, hα.1, hα.2]⟩

end PaperLib.UnitCommitment

namespace Optimization.CrossEntropy

section SmoothedUpdates

variable {ι : Type*}

/-- Unit-box `[0, 1]^ι` invariance along `smoothTrajectory` for `α ∈ [0, 1]`. -/
theorem isUnitBoxVec_smoothTrajectory {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {v₀ : ι → ℝ} (hv₀ : PaperLib.UnitCommitment.IsUnitBoxVec v₀)
    {vElite : ℕ → ι → ℝ} (he : ∀ n : ℕ, PaperLib.UnitCommitment.IsUnitBoxVec (vElite n))
    (n : ℕ) :
    PaperLib.UnitCommitment.IsUnitBoxVec (smoothTrajectory α v₀ vElite n) := by
  induction n with
  | zero => exact hv₀
  | succ k ih => exact (he k).smoothUpdate hα ih

/-- Strict interior persistence under `smoothUpdate` for `0 ≤ α < 1`, `vElite ∈ [0, 1]^ι`, and
`vPrev ∈ (0, 1)^ι`. -/
theorem smoothUpdate_mem_Ioo_of_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {vElite vPrev : ι → ℝ} (he : PaperLib.UnitCommitment.IsUnitBoxVec vElite)
    (hp : ∀ j : ι, vPrev j ∈ Set.Ioo (0 : ℝ) 1) (j : ι) :
    smoothUpdate α vElite vPrev j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hej := (PaperLib.UnitCommitment.isUnitBoxVec_iff vElite).mp he j
  have h1α : 0 < 1 - α := sub_pos.mpr hα1; rw [smoothUpdate_apply]
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hα0 hej.1) (mul_pos h1α (hp j).1), ?_⟩
  linarith [mul_le_of_le_one_right hα0 hej.2, mul_lt_of_lt_one_right h1α (hp j).2]

/-- Strict interior persistence along `smoothTrajectory` when `0 ≤ α < 1` and `v₀ ∈ (0, 1)^ι`. -/
theorem smoothTrajectory_mem_Ioo_of_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {v₀ : ι → ℝ} (hv₀ : ∀ j : ι, v₀ j ∈ Set.Ioo (0 : ℝ) 1)
    {vElite : ℕ → ι → ℝ} (he : ∀ n : ℕ, PaperLib.UnitCommitment.IsUnitBoxVec (vElite n))
    (n : ℕ) (j : ι) :
    smoothTrajectory α v₀ vElite n j ∈ Set.Ioo (0 : ℝ) 1 := by
  suffices h : ∀ k : ℕ, ∀ i : ι, smoothTrajectory α v₀ vElite k i ∈ Set.Ioo (0 : ℝ) 1 from h n j
  intro k; induction k with
  | zero => exact hv₀
  | succ m ih => exact fun i ↦ smoothUpdate_mem_Ioo_of_lt_one hα0 hα1 (he m) ih i

/-- **Non-finite-termination of smoothed updates**: on nonempty `ι`, if `0 ≤ α < 1`,
`v₀ ∈ (0, 1)^ι`, and `vElite n ∈ [0, 1]^ι` for all `n`, then `smoothTrajectory α v₀ vElite n` is
never binary. -/
theorem not_isBinaryVec_smoothTrajectory_of_lt_one [Nonempty ι] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {v₀ : ι → ℝ} (hv₀ : ∀ j : ι, v₀ j ∈ Set.Ioo (0 : ℝ) 1)
    {vElite : ℕ → ι → ℝ} (he : ∀ n : ℕ, PaperLib.UnitCommitment.IsUnitBoxVec (vElite n))
    (n : ℕ) :
    ¬ PaperLib.UnitCommitment.IsBinaryVec (smoothTrajectory α v₀ vElite n) := by
  intro hbin; let j₀ : ι := Classical.arbitrary ι
  have hmem := smoothTrajectory_mem_Ioo_of_lt_one hα0 hα1 hv₀ he n j₀
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff _).mp hbin j₀ with h0 | h1 <;>
    linarith [hmem.1, hmem.2]

/-- Coordinate-sum affine law for `smoothUpdate`. -/
theorem sum_smoothUpdate_eq [Fintype ι] (α : ℝ) (vElite vPrev : ι → ℝ) :
    ∑ j : ι, smoothUpdate α vElite vPrev j =
      α * (∑ j : ι, vElite j) + (1 - α) * ∑ j : ι, vPrev j := by
  simp_rw [smoothUpdate_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Expected-cardinality conservation** along `smoothTrajectory`. -/
theorem sum_smoothTrajectory_eq [Fintype ι] (α : ℝ) {v₀ : ι → ℝ} {vElite : ℕ → ι → ℝ}
    {c : ℝ} (hv₀ : ∑ j : ι, v₀ j = c) (he : ∀ n : ℕ, ∑ j : ι, vElite n j = c) (n : ℕ) :
    ∑ j : ι, smoothTrajectory α v₀ vElite n j = c := by
  induction n with
  | zero => exact hv₀
  | succ k ih => rw [smoothTrajectory_succ, sum_smoothUpdate_eq, he k, ih]; ring

/-- Coordinatewise geometric decay of `smoothTrajectory` toward a constant target `z`. -/
theorem smoothTrajectory_const_sub (α : ℝ) (v₀ z : ι → ℝ) (n : ℕ) (j : ι) :
    smoothTrajectory α v₀ (fun _ ↦ z) n j - z j = (1 - α) ^ n * (v₀ j - z j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [smoothTrajectory_succ, smoothUpdate_apply]
    calc
      α * z j + (1 - α) * smoothTrajectory α v₀ (fun _ ↦ z) k j - z j
          = (1 - α) * (smoothTrajectory α v₀ (fun _ ↦ z) k j - z j) := by ring
      _ = (1 - α) ^ (k + 1) * (v₀ j - z j) := by rw [ih]; ring

/-- Exact geometric contraction toward a constant target `z : ι → ℝ` in the sup metric `dist`. -/
theorem smoothTrajectory_const_dist_eq [Fintype ι] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (v₀ z : ι → ℝ) (n : ℕ) :
    dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z = (1 - α) ^ n * dist v₀ z := by
  calc
    dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z
        = ‖smoothTrajectory α v₀ (fun _ ↦ z) n - z‖ := dist_eq_norm _ _
    _ = ‖((1 - α) ^ n) • (v₀ - z)‖ := by congr 1; ext j; simp [smoothTrajectory_const_sub]
    _ = ‖(1 - α) ^ n‖ * ‖v₀ - z‖ := norm_smul _ _
    _ = (1 - α) ^ n * dist v₀ z := by
          rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα.2) n), dist_eq_norm]

/-- **Geometric contraction to a binary target**: sup-norm distance decays identically as
`(1 - α) ^ n * dist v₀ z` and is bounded by `(1 - α) ^ n` when `v₀ ∈ [0, 1]^ι`. -/
theorem smoothTrajectory_const_binary_dist_eq [Fintype ι] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {v₀ z : ι → ℝ} (hv₀ : PaperLib.UnitCommitment.IsUnitBoxVec v₀)
    (hz : PaperLib.UnitCommitment.IsBinaryVec z) (n : ℕ) :
    dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z = (1 - α) ^ n * dist v₀ z ∧
      dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z ≤ (1 - α) ^ n := by
  have heq := smoothTrajectory_const_dist_eq hα v₀ z n
  refine ⟨heq, heq.trans_le (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα.2) n) ?_)⟩
  rw [dist_pi_le_iff zero_le_one]; intro j
  have hvj := (PaperLib.UnitCommitment.isUnitBoxVec_iff v₀).mp hv₀ j
  rw [Real.dist_eq, abs_sub_le_iff]
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff z).mp hz j with hj0 | hj1 <;>
    [rw [hj0]; rw [hj1]] <;> constructor <;> linarith

/-- Coordinatewise `ℓ^∞` `ε`-closeness to a binary vector. -/
def IsEpsBinary (ε : ℝ) (v : ι → ℝ) : Prop :=
  ∃ z : ι → ℝ, PaperLib.UnitCommitment.IsBinaryVec z ∧ ∀ j : ι, |v j - z j| ≤ ε

theorem isEpsBinary_def (ε : ℝ) (v : ι → ℝ) :
    IsEpsBinary ε v =
      (∃ z : ι → ℝ, PaperLib.UnitCommitment.IsBinaryVec z ∧ ∀ j : ι, |v j - z j| ≤ ε) :=
  rfl

@[simp, grind =] lemma isEpsBinary_iff (ε : ℝ) (v : ι → ℝ) :
    IsEpsBinary ε v ↔
      ∃ z : ι → ℝ, PaperLib.UnitCommitment.IsBinaryVec z ∧ ∀ j : ι, |v j - z j| ≤ ε :=
  Iff.rfl

lemma isEpsBinary_zero_iff (v : ι → ℝ) :
    IsEpsBinary 0 v ↔ PaperLib.UnitCommitment.IsBinaryVec v := by
  refine ⟨fun ⟨z, hz, hle⟩ ↦ ?_, fun hv ↦ ⟨v, hv, fun j ↦ by simp⟩⟩
  rwa [show v = z from funext fun j ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hle j))]

/-- On `[0, 1]^ι`, `IsEpsBinary ε v` holds iff every coordinate satisfies `v j ≤ ε ∨ 1 - ε ≤ v j`.
-/
theorem isEpsBinary_iff_of_isUnitBoxVec {ε : ℝ} {v : ι → ℝ}
    (hv : PaperLib.UnitCommitment.IsUnitBoxVec v) :
    IsEpsBinary ε v ↔ ∀ j : ι, v j ≤ ε ∨ 1 - ε ≤ v j := by
  classical
  have hvj := (PaperLib.UnitCommitment.isUnitBoxVec_iff v).mp hv
  refine ⟨fun ⟨z, hz, hle⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ if v j ≤ ε then 0 else 1, ?_, fun j ↦ ?_⟩⟩
  · rcases (PaperLib.UnitCommitment.isBinaryVec_iff z).mp hz j with hj0 | hj1
    · left; have := hle j; rwa [hj0, sub_zero, abs_of_nonneg (hvj j).1] at this
    · right; have := hle j; rw [hj1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hvj j).2)] at this
      linarith
  · rw [PaperLib.UnitCommitment.isBinaryVec_iff]; intro j; split_ifs <;> simp
  · dsimp only; split_ifs with hj
    · rwa [sub_zero, abs_of_nonneg (hvj j).1]
    · have := (h j).resolve_left hj; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hvj j).2)]
      linarith

/-- **Finite-time `ε`-binary convergence** for `α ∈ (0, 1]`, binary target `z`, and `ε > 0`. -/
theorem exists_isEpsBinary_smoothTrajectory_const [Finite ι] {α ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (v₀ : ι → ℝ) {z : ι → ℝ} (hz : PaperLib.UnitCommitment.IsBinaryVec z)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, IsEpsBinary ε (smoothTrajectory α v₀ (fun _ ↦ z) n) := by
  let _ := Fintype.ofFinite ι; have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have htend : Tendsto (fun n : ℕ ↦ (1 - α) ^ n * dist v₀ z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 (sub_lt_self 1 hα0)).mul_const
      (dist v₀ z)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun n hn ↦ ⟨z, hz, fun j ↦ ?_⟩⟩
  have hdist : dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z ≤ ε := by
    rw [smoothTrajectory_const_dist_eq ⟨hα0.le, hα1⟩ v₀ z n]
    have hball := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg h1α0 n) dist_nonneg)] at hball; exact hball.le
  exact ((dist_le_pi_dist (smoothTrajectory α v₀ (fun _ ↦ z) n) z j).trans hdist).trans_eq'
    (Real.dist_eq _ _)

end SmoothedUpdates

/-! ### Order-statistic elite slices vs. threshold level sets -/

section EliteSlices

variable {ι : Type*}

/-- The `m`-element order-statistic elite index slice under sorting permutation `σ`. -/
def eliteSliceIndices {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ (σ.symm i).val < m

theorem eliteSliceIndices_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ) :
    eliteSliceIndices σ m = Finset.univ.filter fun i : Fin N ↦ (σ.symm i).val < m := rfl

@[simp, grind =] lemma mem_eliteSliceIndices_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ)
    (i : Fin N) : i ∈ eliteSliceIndices σ m ↔ (σ.symm i).val < m := by simp [eliteSliceIndices_def]

/-- Exact cardinality of `eliteSliceIndices σ m` is `min m N`. -/
theorem card_eliteSliceIndices {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ) :
    (eliteSliceIndices σ m).card = min m N := by
  have heq : eliteSliceIndices σ m =
      (Finset.univ.filter fun k : Fin N ↦ k.val < m).map σ.toEmbedding := by
    ext i; simp only [mem_eliteSliceIndices_iff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨σ.symm i, h, by simp⟩, fun ⟨k, hk, hki⟩ ↦ by simpa [← hki] using hk⟩
  rw [heq, Finset.card_map]
  have hfilter : Finset.univ.filter (fun k : Fin N ↦ k.val < m) =
      (Finset.range (min m N)).attach.map
        ⟨fun x ↦ ⟨x.val, (Finset.mem_range.mp x.property).trans_le (min_le_right m N)⟩,
          fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.val, Finset.mem_range.mpr (lt_min hk k.isLt)⟩, rfl⟩,
      fun ⟨⟨x, hx⟩, hxk⟩ ↦ by rw [← hxk]; exact (Finset.mem_range.mp hx).trans_le (min_le_left m N)⟩
  rw [hfilter, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Threshold sublevel index set `{i : Fin N | S (X i) ≤ γ}`. -/
noncomputable def eliteLevelSet {N : ℕ} (S : (ι → Bool) → ℝ) (X : Fin N → ι → Bool) (γ : ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ S (X i) ≤ γ

theorem eliteLevelSet_def {N : ℕ} (S : (ι → Bool) → ℝ) (X : Fin N → ι → Bool) (γ : ℝ) :
    eliteLevelSet S X γ = Finset.univ.filter fun i : Fin N ↦ S (X i) ≤ γ := rfl

@[simp, grind =] lemma mem_eliteLevelSet_iff {N : ℕ} (S : (ι → Bool) → ℝ) (X : Fin N → ι → Bool)
    (γ : ℝ) (i : Fin N) : i ∈ eliteLevelSet S X γ ↔ S (X i) ≤ γ := by simp [eliteLevelSet_def]

/-- **Order-statistic elite slice inclusion** in the cutoff threshold level set. -/
theorem eliteSliceIndices_subset_eliteLevelSet {N m : ℕ} (hm0 : 0 < m) (hmN : m ≤ N)
    (σ : Equiv.Perm (Fin N)) (S : (ι → Bool) → ℝ) (X : Fin N → ι → Bool)
    (hmono : Monotone fun k : Fin N ↦ S (X (σ k))) :
    eliteSliceIndices σ m ⊆
      eliteLevelSet S X (S (X (σ ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmN⟩))) := by
  intro i hi; rw [mem_eliteSliceIndices_iff] at hi
  rw [mem_eliteLevelSet_iff, ← Equiv.apply_symm_apply σ i]
  exact hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))

/-- **Exact slice–level-set equality** when `m = N` or there is a strict score gap at `m - 1 < m`.
-/
theorem eliteSliceIndices_eq_eliteLevelSet_of_strict {N m : ℕ} (hm0 : 0 < m) (hmN : m ≤ N)
    (σ : Equiv.Perm (Fin N)) (S : (ι → Bool) → ℝ) (X : Fin N → ι → Bool)
    (hmono : Monotone fun k : Fin N ↦ S (X (σ k)))
    (hgap : ∀ hlt : m < N,
      S (X (σ ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmN⟩)) < S (X (σ ⟨m, hlt⟩))) :
    eliteSliceIndices σ m =
      eliteLevelSet S X (S (X (σ ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt hm0 zero_lt_one) hmN⟩))) := by
  refine Finset.Subset.antisymm
    (eliteSliceIndices_subset_eliteLevelSet hm0 hmN σ S X hmono) fun i hi ↦ ?_
  rw [mem_eliteLevelSet_iff] at hi; rw [mem_eliteSliceIndices_iff]
  by_cases hm_eq : m = N
  · subst hm_eq; exact (σ.symm i).isLt
  · have hm_lt : m < N := lt_of_le_of_ne hmN hm_eq; by_contra hnot
    have h1 : S (X (σ ⟨m, hm_lt⟩)) ≤ S (X (σ (σ.symm i))) :=
      hmono (Fin.le_def.mpr (not_lt.mp hnot))
    rw [Equiv.apply_symm_apply] at h1; linarith [hgap hm_lt]

end EliteSlices

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- **Witness (a) — Interior unique Bernoulli MLE and KL optimality on `Fin 3` samples**. -/
theorem witness_interior_bernoulli_mle_fin3 :
    let X : Fin 3 → Fin 2 → Bool := ![![true, false], ![true, false], ![false, true]]
    let w : Fin 3 → ℝ := 1
    let vHat : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let vUnif : Fin 2 → ℝ := fun _ ↦ 1 / 2
    eliteMean X w = vHat ∧ (∀ j : Fin 2, vHat j ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsMaxOn (bernoulliLogLik X w) {v : Fin 2 → ℝ | ∀ j, v j ∈ Set.Ioo (0 : ℝ) 1} vHat ∧
      (∀ v : Fin 2 → ℝ, v ∈ {u : Fin 2 → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} →
        IsMaxOn (bernoulliLogLik X w) {u : Fin 2 → ℝ | ∀ j, u j ∈ Set.Ioo (0 : ℝ) 1} v →
        v = vHat) ∧
      bernoulliLogLik X w vUnif < bernoulliLogLik X w vHat := by
  intro X w vHat vUnif
  have hw : ∀ k : Fin 3, 0 ≤ w k := fun _ ↦ zero_le_one
  have hw_sum : 0 < eliteWeightSum w := by simp [w, eliteWeightSum_def]
  have hmean : eliteMean X w = vHat := by
    ext j; fin_cases j <;>
    · simp only [eliteMean_apply, eliteWeightSum_def, Fin.sum_univ_three, Pi.one_apply, X, w,
        vHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
      norm_num
  have hint : ∀ j : Fin 2, eliteMean X w j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hmean]; intro j; fin_cases j <;> norm_num [vHat]
  have hunif : ∀ j : Fin 2, vUnif j ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num [vUnif]
  refine ⟨hmean, ?_, ?_, ?_, ?_⟩
  · rwa [← hmean]
  · rw [← hmean]; exact isMaxOn_bernoulliLogLik_eliteMean (by decide) X hw hw_sum hint
  · intro v hv hmax; rw [← hmean]
    exact eq_eliteMean_of_isMaxOn_bernoulliLogLik (by decide) X hw hw_sum hint hv hmax
  · let p : Fin 2 → unitInterval := fun j ↦ ⟨eliteMean X w j, eliteMean_mem_Icc X hw hw_sum j⟩
    let q : Fin 2 → unitInterval := fun j ↦ ⟨vUnif j, (hunif j).1.le, (hunif j).2.le⟩
    have hgap := bernoulliLogLik_sub_eq_toReal_klDiv X hw hw_sum hunif
    have hfin : klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≠ ∞ :=
      (klDiv_bernoulliProdMeasure_ne_top_iff p q).mpr fun j ↦
        binaryKL_ne_top_of_pos_of_lt_one (p j) (hunif j).1 (hunif j).2
    have hne0 : klDiv (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≠ 0 := by
      intro h0
      have hsing := congrArg (fun μ : Measure (Fin 2 → Bool) ↦ μ.real {![true, false]})
        ((klDiv_eq_zero_iff).mp h0)
      rw [bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton,
        show (fun i ↦ (p i : ℝ)) = vHat from by ext i; exact congrFun hmean i] at hsing
      simp [q, bernoulliProdWeight_apply, Fin.prod_univ_two, vHat, vUnif] at hsing
      norm_num at hsing
    have hkl_pos := ENNReal.toReal_pos hne0 hfin
    have hcoeff : 0 < eliteWeightSum w / (Fintype.card (Fin 3) : ℝ) := by
      rw [Fintype.card_fin]; exact div_pos hw_sum (by norm_num)
    rw [← hmean]; linarith [mul_pos hcoeff hkl_pos]

/-- **Witness (b) — Boundary-degenerate `0`/`1` MLE and strict interior persistence**. -/
theorem witness_boundary_mle_and_interior_persistence :
    let X : Fin 3 → Fin 3 → Bool := ![![false, true, true], ![false, true, false],
      ![false, true, true]]
    let w : Fin 3 → ℝ := 1
    let vHat : Fin 3 → ℝ := ![0, 1, 2 / 3]
    let z : Fin 3 → ℝ := ![0, 1, 1]
    let v₀ : Fin 3 → ℝ := fun _ ↦ 1 / 5
    eliteMean X w = vHat ∧ ¬ (∀ j : Fin 3, vHat j ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsMaxOn (bernoulliLogLik X w)
        {v : Fin 3 → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec v ∧
          ∀ j : Fin 3, IsSupportedProb (vHat j) (v j)} vHat ∧
      (∀ v : Fin 3 → ℝ,
        v ∈ {u : Fin 3 → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
          ∀ j : Fin 3, IsSupportedProb (vHat j) (u j)} →
        IsMaxOn (bernoulliLogLik X w)
          {u : Fin 3 → ℝ | PaperLib.UnitCommitment.IsUnitBoxVec u ∧
            ∀ j : Fin 3, IsSupportedProb (vHat j) (u j)} v →
        v = vHat) ∧
      (∀ n : ℕ, (∀ j : Fin 3, smoothTrajectory (7 / 10) v₀ (fun _ ↦ z) n j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ¬ PaperLib.UnitCommitment.IsBinaryVec (smoothTrajectory (7 / 10) v₀ (fun _ ↦ z) n) ∧
        dist (smoothTrajectory (7 / 10) v₀ (fun _ ↦ z) n) z =
          (3 / 10 : ℝ) ^ n * dist v₀ z) := by
  intro X w vHat z v₀
  have hw : ∀ k : Fin 3, 0 ≤ w k := fun _ ↦ zero_le_one
  have hw_sum : 0 < eliteWeightSum w := by simp [w, eliteWeightSum_def]
  have hmean : eliteMean X w = vHat := by
    ext j; fin_cases j <;>
    · simp only [eliteMean_apply, eliteWeightSum_def, Fin.sum_univ_three, Pi.one_apply, X, w,
        vHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
      norm_num
  have hv₀_int : ∀ j : Fin 3, v₀ j ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num [v₀]
  have hz_box : PaperLib.UnitCommitment.IsUnitBoxVec z :=
    (PaperLib.UnitCommitment.isUnitBoxVec_iff _).mpr fun j ↦ by fin_cases j <;> norm_num [z]
  refine ⟨hmean, ?_, ?_, ?_, fun n ↦ ?_⟩
  · intro hall; have h0 := hall 0; simp only [vHat, Matrix.cons_val_zero, Set.mem_Ioo] at h0
    linarith
  · rw [← hmean]; exact isMaxOn_bernoulliLogLik_eliteMean_supported X hw hw_sum
  · intro v hv hmax; rw [← hmean] at hv hmax ⊢
    exact eq_eliteMean_of_isMaxOn_bernoulliLogLik_supported (by decide) X hw hw_sum hv hmax
  · refine ⟨smoothTrajectory_mem_Ioo_of_lt_one (by norm_num) (by norm_num) hv₀_int
        (fun _ ↦ hz_box) n,
      not_isBinaryVec_smoothTrajectory_of_lt_one (by norm_num) (by norm_num) hv₀_int
        (fun _ ↦ hz_box) n, ?_⟩
    simpa [show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num] using
      smoothTrajectory_const_dist_eq (α := 7 / 10) ⟨by norm_num, by norm_num⟩ v₀ z n

/-- **Witness (c) — Tie-breaking slice strictly smaller than threshold level set on `Fin 4`**. -/
theorem witness_tie_breaking_slice_ssubset_fin4 :
    let S : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    let X : Fin 4 → Fin 2 → Bool := ![![true, true], ![true, false], ![false, false],
      ![false, true]]
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := ![2, 1, 3, 0], invFun := ![3, 1, 0, 2],
        left_inv := by decide, right_inv := by decide }
    Monotone (fun k : Fin 4 ↦ S (X (σ k))) ∧
      eliteSliceIndices σ 2 ⊂ eliteLevelSet S X (S (X (σ 1))) ∧
      (eliteSliceIndices σ 2).card < (eliteLevelSet S X (S (X (σ 1)))).card ∧
      eliteSliceIndices σ 3 = eliteLevelSet S X (S (X (σ 2))) := by
  intro S X σ
  have hS : ∀ k : Fin 4, S (X (σ k)) = ![0, 1, 1, 2] k := fun k ↦ by
    fin_cases k <;> simp [S, X, σ, one_add_one_eq_two]
  have hmono : Monotone fun k : Fin 4 ↦ S (X (σ k)) := fun a b hab ↦ by
    dsimp only; rw [hS a, hS b]; fin_cases a <;> fin_cases b <;> simp_all
  have hsub := eliteSliceIndices_subset_eliteLevelSet (N := 4) (m := 2) (by decide) (by decide)
    σ S X hmono
  have hmem3 : (3 : Fin 4) ∈ eliteLevelSet S X (S (X (σ 1))) := by
    rw [mem_eliteLevelSet_iff, show S (X 3) = 1 by simp [S, X], hS 1]; norm_num
  have hnot3 : (3 : Fin 4) ∉ eliteSliceIndices σ 2 := by rw [mem_eliteSliceIndices_iff]; decide
  have hssub : eliteSliceIndices σ 2 ⊂ eliteLevelSet S X (S (X (σ 1))) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot3 (heq ▸ hmem3)⟩
  refine ⟨hmono, hssub, Finset.card_lt_card hssub, ?_⟩
  refine eliteSliceIndices_eq_eliteLevelSet_of_strict (N := 4) (m := 3) (by decide) (by decide)
    σ S X hmono ?_
  intro _; rw [hS ⟨3 - 1, by decide⟩, hS ⟨3, by decide⟩]; norm_num

end Witnesses

end Optimization.CrossEntropy
