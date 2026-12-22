module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Uniform Subset Measures, Convex Property Equivalence, and Balls-into-Bins

This module develops the uniform `m`-subset probability model `uniformSetMeasure ι m` on
`Set ι`, its binomial mixture bridge to `setBer(Set.univ, p)`, Janson–Łuczak–Ruciński
equivalence inequalities for monotone and convex subset properties, explicit Chebyshev tail
lower bounds for binomial laws, and balls-into-bins tail bounds on uniform product spaces
`Fin n → B`:

1. **Uniform `m`-subset probability measure & binomial mixture**:
   - `uniformSetMeasure ι m := uniformOn {S : Set ι | S.ncard = m}` with exact cardinality,
     probability-measure, zero-above-cardinality, `ℝ≥0∞`/`ℝ` event evaluation, and complementation
     formulas.
   - Measure-level, `ℝ≥0∞`, and `ℝ` binomial mixture identities decomposing `setBer(Set.univ, p)`
     as a `Bin(Fintype.card ι, p)` mixture of `uniformSetMeasure ι m`.
   - Exact ambient binomial cardinality law `hasLaw_ncard_setBernoulli`.
2. **Convex subset properties and Janson–Łuczak–Ruciński comparison**:
   - `IsConvexProperty P` (order-convex families of subsets), characterization as intersections
     `U ∩ L` of an upper set and a lower set, and local LYM double-counting monotonicity of
     `(uniformSetMeasure ι m).real` on upper and lower sets.
   - General binomial-to-uniform comparison inequalities for upper, lower, and convex properties.
   - Explicit Chebyshev half-mass bounds `half_le_binomial_real_le_of_mean_le` and
     `half_le_binomial_real_ge_of_mean_ge` for `Bin(N, p)` at `± 3 √m` offsets, yielding the
     factor-`2` convex equivalence bound
     `uniformSetMeasure_real_compl_le_two_mul_of_isConvexProperty`.
3. **Balls-into-bins uniform sampling**:
   - Exact `Bin(n, (Fintype.card B)⁻¹)` law of each bin load under
     `uniformOn (Set.univ : Set (Fin n → B))`.
   - Exact single-bin emptiness probability `(1 - M⁻¹) ^ n`, exponential upper bound
     `exp (-n / M)`, union bounds for existence of an empty bin, and Bennett-rate multiplicative
     Chernoff upper-load bound `M * (exp 2 / 27) ^ (n / M)` for existence of a bin with load at
     least `3 * (n / M)`.
4. **Concrete witnesses**:
   - Positive witness on `Fin 3` verifying strict convexity (neither upper nor lower), the exact
     binomial mixture identity, and the nontrivial convex comparison inequality.
   - Negative witness showing `{∅, Set.univ}` on `Fin 2` is not a convex property.

## Main declarations

- `ProbabilityTheory.uniformSetMeasure`, `ProbabilityTheory.uniformSetMeasure_def`,
  `ProbabilityTheory.ncard_setOf_ncard_eq`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSetMeasure`,
  `ProbabilityTheory.uniformSetMeasure_eq_zero_of_lt`,
  `ProbabilityTheory.uniformSetMeasure_apply`,
  `ProbabilityTheory.uniformSetMeasure_real_apply`,
  `ProbabilityTheory.uniformSetMeasure_real_compl`: uniform `m`-subset probability measure API.
- `ProbabilityTheory.setBernoulli_univ_eq_sum_uniformSetMeasure`,
  `ProbabilityTheory.setBernoulli_univ_apply_eq_sum_uniformSetMeasure`,
  `ProbabilityTheory.setBernoulli_univ_real_apply_eq_sum_uniformSetMeasure`,
  `ProbabilityTheory.hasLaw_ncard_setBernoulli`: binomial mixture decomposition and subset
  cardinality law for `setBer(Set.univ, p)`.
- `ProbabilityTheory.IsConvexProperty`, `ProbabilityTheory.isConvexProperty_def`,
  `ProbabilityTheory.isConvexProperty_iff`, `ProbabilityTheory.IsConvexProperty.inter`,
  `ProbabilityTheory.isConvexProperty_of_isUpperSet`,
  `ProbabilityTheory.isConvexProperty_of_isLowerSet`,
  `ProbabilityTheory.isConvexProperty_iff_exists_isUpperSet_isLowerSet`,
  `ProbabilityTheory.uniformSetMeasure_real_mono_of_isUpperSet`,
  `ProbabilityTheory.uniformSetMeasure_real_anti_of_isLowerSet`,
  `ProbabilityTheory.uniformSetMeasure_real_compl_mul_binomial_le_of_isUpperSet`,
  `ProbabilityTheory.uniformSetMeasure_real_compl_mul_binomial_le_of_isLowerSet`,
  `ProbabilityTheory.uniformSetMeasure_real_compl_le_of_isConvexProperty`,
  `ProbabilityTheory.half_le_binomial_real_le_of_mean_le`,
  `ProbabilityTheory.half_le_binomial_real_ge_of_mean_ge`,
  `ProbabilityTheory.uniformSetMeasure_real_compl_le_two_mul_of_isConvexProperty`: convex
  properties, layer monotonicity, Chebyshev tail lower bounds, and Janson–Łuczak–Ruciński
  equivalence inequalities.
- `ProbabilityTheory.hasLaw_binLoad_uniformOn`, `ProbabilityTheory.uniformOn_bin_empty_eq`,
  `ProbabilityTheory.uniformOn_bin_empty_le`,
  `ProbabilityTheory.uniformOn_exists_empty_bin_le_pow`,
  `ProbabilityTheory.uniformOn_exists_empty_bin_le`,
  `ProbabilityTheory.exp_neg_mul_bennettRate_two`,
  `ProbabilityTheory.uniformOn_binLoad_ge_three_mul_le`,
  `ProbabilityTheory.uniformOn_exists_binLoad_ge_three_mul_le`: balls-into-bins bin-load law,
  emptiness bounds, and maximum-load Chernoff bound.
- `ProbabilityTheory.exists_fin3_convexProperty_jlr_witness`,
  `ProbabilityTheory.not_isConvexProperty_empty_univ_fin2`: concrete positive and negative
  witnesses.

## References

- S. Janson, T. Łuczak, A. Ruciński, *Random Graphs*, Wiley, 2000, Chapter 1 (asymptotic
  equivalence of binomial and uniform models for monotone and convex properties).
* Brett Leroux, Luis Rademacher, *Expansion of random $0/1$ polytopes*, arXiv:2207.03627 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Uniform `m`-subset probability measure and binomial mixture -/

section UniformSubsetMeasure

/-- The uniform probability measure on `m`-element subsets of `ι`, defined as
`ProbabilityTheory.uniformOn {S : Set ι | S.ncard = m}`. -/
noncomputable def uniformSetMeasure (ι : Type*) (m : ℕ) : Measure (Set ι) :=
  ProbabilityTheory.uniformOn {S : Set ι | S.ncard = m}

/-- Definitional unfolding of `ProbabilityTheory.uniformSetMeasure`. -/
theorem uniformSetMeasure_def (ι : Type*) (m : ℕ) :
    uniformSetMeasure ι m = ProbabilityTheory.uniformOn {S : Set ι | S.ncard = m} := rfl

/-- On a finite type `ι`, the collection `{S : Set ι | S.ncard = m}` of `m`-element subsets has
`ncard` equal to `(Fintype.card ι).choose m`. -/
@[simp]
theorem ncard_setOf_ncard_eq {ι : Type*} [Fintype ι] (m : ℕ) :
    {S : Set ι | S.ncard = m}.ncard = (Fintype.card ι).choose m := by
  have heq : {S : Set ι | S.ncard = m} = {S : Set ι | S ⊆ (Set.univ : Set ι) ∧ S.ncard = m} := by
    ext S; simp
  rw [heq, Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set ι)), Set.ncard_univ,
    Nat.card_eq_fintype_card]

private lemma ncard_le_fintype_card {ι : Type*} [Fintype ι] (S : Set ι) :
    S.ncard ≤ Fintype.card ι := by
  have h := Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite (Set.univ : Set ι))
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h

/-- Whenever `m ≤ Fintype.card ι`, `uniformSetMeasure ι m` is a probability measure. -/
theorem isProbabilityMeasure_uniformSetMeasure {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : m ≤ Fintype.card ι) :
    IsProbabilityMeasure (uniformSetMeasure ι m) := by
  have hfin : {S : Set ι | S.ncard = m}.Finite := Set.toFinite _
  have hne : {S : Set ι | S.ncard = m}.Nonempty := by
    rw [← Set.ncard_pos hfin, ncard_setOf_ncard_eq]
    exact Nat.choose_pos hm
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn hfin hne

/-- When `Fintype.card ι < m`, the `m`-subset layer is empty and `uniformSetMeasure ι m = 0`. -/
theorem uniformSetMeasure_eq_zero_of_lt {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : Fintype.card ι < m) :
    uniformSetMeasure ι m = 0 := by
  have hempty : {S : Set ι | S.ncard = m} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ((ncard_le_fintype_card S).trans_lt hm).ne
  simp [uniformSetMeasure_def, hempty]

/-- Exact `ℝ≥0∞` event probability under `uniformSetMeasure ι m` on a finite type `ι`. -/
theorem uniformSetMeasure_apply {ι : Type*} [Fintype ι] (m : ℕ) (A : Set (Set ι)) :
    uniformSetMeasure ι m A =
      ({S ∈ A | S.ncard = m}.ncard : ℝ≥0∞) / ((Fintype.card ι).choose m : ℝ≥0∞) := by
  classical
  by_cases hm : m ≤ Fintype.card ι
  · let L : Set (Set ι) := {S | S.ncard = m}
    have hfinL : L.Finite := Set.toFinite L
    have hfinA : A.Finite := Set.toFinite A
    have hfinLA : (L ∩ A).Finite := hfinL.inter_of_left A
    have hinter : #(hfinL.toFinset ∩ hfinA.toFinset) = {S ∈ A | S.ncard = m}.ncard := by
      have htf : hfinL.toFinset ∩ hfinA.toFinset = hfinLA.toFinset :=
        (Set.Finite.toFinset_inter hfinL hfinA (h := hfinLA)).symm
      rw [htf, ← Set.ncard_eq_toFinset_card (L ∩ A) hfinLA]
      congr 1; ext S; simp [L, and_comm]
    have hcardL : #hfinL.toFinset = (Fintype.card ι).choose m := by
      rw [← Set.ncard_eq_toFinset_card L hfinL, ncard_setOf_ncard_eq]
    rw [uniformSetMeasure_def]
    change ProbabilityTheory.uniformOn L A = _
    conv_lhs => rw [← Set.Finite.coe_toFinset hfinL, ← Set.Finite.coe_toFinset hfinA]
    rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcardL]
  · rw [uniformSetMeasure_eq_zero_of_lt (lt_of_not_ge hm),
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
    have hempty : {S ∈ A | S.ncard = m} = ∅ := by
      ext S
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hS
      exact hm (hS ▸ ncard_le_fintype_card S)
    simp [hempty]

/-- Exact real event probability under `uniformSetMeasure ι m` on a finite type `ι`. -/
theorem uniformSetMeasure_real_apply {ι : Type*} [Fintype ι] (m : ℕ) (A : Set (Set ι)) :
    (uniformSetMeasure ι m).real A =
      ({S ∈ A | S.ncard = m}.ncard : ℝ) / ((Fintype.card ι).choose m : ℝ) := by
  rw [measureReal_def, uniformSetMeasure_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Complementation formula for `(uniformSetMeasure ι m).real` when `m ≤ Fintype.card ι`. -/
theorem uniformSetMeasure_real_compl {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : m ≤ Fintype.card ι) (A : Set (Set ι)) :
    (uniformSetMeasure ι m).real Aᶜ = 1 - (uniformSetMeasure ι m).real A := by
  have : IsProbabilityMeasure (uniformSetMeasure ι m) :=
    isProbabilityMeasure_uniformSetMeasure hm
  exact probReal_compl_eq_one_sub (Set.toFinite A).measurableSet

private lemma setBernoulli_univ_inter_ncard_eq {ι : Type*} [Fintype ι] (p : unitInterval)
    (A : Set (Set ι)) (m : ℕ) :
    setBer((Set.univ : Set ι), p) (A ∩ {S : Set ι | S.ncard = m}) =
      ({S ∈ A | S.ncard = m}.ncard : ℝ≥0∞) *
        (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m) := by
  classical
  let E : Set (Set ι) := A ∩ {S : Set ι | S.ncard = m}
  have hfin : E.Finite := Set.toFinite E
  have hE_eq : E = ⋃ S ∈ hfin.toFinset, ({S} : Set (Set ι)) := by ext S; simp [E]
  have hdisj : (hfin.toFinset : Set (Set ι)).PairwiseDisjoint (fun S ↦ ({S} : Set (Set ι))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  change setBer((Set.univ : Set ι), p) E = _
  conv_lhs => rw [hE_eq]
  rw [measure_biUnion_finset hdisj (fun S _ ↦ measurableSet_singleton S)]
  have hterm : ∀ S ∈ hfin.toFinset,
      setBer((Set.univ : Set ι), p) {S} =
        (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m) := fun S hS ↦ by
    have hSm : S.ncard = m := (hfin.mem_toFinset.mp hS).2
    rw [setBernoulli_singleton p (Set.subset_univ S) (Set.toFinite _),
      Set.ncard_sdiff' (Set.subset_univ S) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card, hSm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card E hfin, mul_assoc]
  rfl

/-- **Measure-level binomial mixture identity**: unconditionally for every `p : unitInterval`
(including `0` and `1`), `setBer(Set.univ, p)` is the binomial mixture of
`uniformSetMeasure ι m` over `0 ≤ m ≤ Fintype.card ι`. -/
theorem setBernoulli_univ_eq_sum_uniformSetMeasure {ι : Type*} [Fintype ι] (p : unitInterval) :
    setBer((Set.univ : Set ι), p) =
      ∑ m ∈ Finset.range (Fintype.card ι + 1),
        (((Fintype.card ι).choose m : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m)) • uniformSetMeasure ι m := by
  classical
  ext A
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hpart : A = ⋃ m ∈ Finset.range (Fintype.card ι + 1),
      A ∩ {S : Set ι | S.ncard = m} := by
    ext S
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hS ↦ ⟨S.ncard, Nat.lt_succ_of_le (ncard_le_fintype_card S), hS, rfl⟩,
      fun ⟨_, _, hS, _⟩ ↦ hS⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Fintype.card ι + 1)) : Set ℕ)
      (fun m ↦ A ∩ {S : Set ι | S.ncard = m}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  conv_lhs => rw [hpart]
  rw [measure_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hc0 : ((Fintype.card ι).choose m : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne'
  have hctop : ((Fintype.card ι).choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [smul_apply, smul_eq_mul, uniformSetMeasure_apply,
    setBernoulli_univ_inter_ncard_eq]
  set c : ℝ≥0∞ := ((Fintype.card ι).choose m : ℝ≥0∞)
  set w : ℝ≥0∞ := (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m)
  calc
    ({S ∈ A | S.ncard = m}.ncard : ℝ≥0∞) *
        (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m)
      = w * (({S ∈ A | S.ncard = m}.ncard : ℝ≥0∞) * (c * c⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]; ring
    _ = c * (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m) *
          (({S ∈ A | S.ncard = m}.ncard : ℝ≥0∞) / c) := by
          rw [div_eq_mul_inv]; ring

/-- `ℝ≥0∞` event law of total probability expressing `setBer(Set.univ, p) A` as a binomial mixture
of `uniformSetMeasure ι m A` for all `p : unitInterval`. -/
theorem setBernoulli_univ_apply_eq_sum_uniformSetMeasure {ι : Type*} [Fintype ι]
    (p : unitInterval) (A : Set (Set ι)) :
    setBer((Set.univ : Set ι), p) A =
      ∑ m ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι).choose m : ℝ≥0∞) * (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card ι - m) * uniformSetMeasure ι m A := by
  conv_lhs => rw [setBernoulli_univ_eq_sum_uniformSetMeasure p]
  simp

/-- Real event law of total probability expressing `(setBer(Set.univ, p)).real A` as a binomial
mixture of `(uniformSetMeasure ι m).real A` unconditionally for all `p : unitInterval`. -/
theorem setBernoulli_univ_real_apply_eq_sum_uniformSetMeasure {ι : Type*} [Fintype ι]
    (p : unitInterval) (A : Set (Set ι)) :
    (setBer((Set.univ : Set ι), p)).real A =
      ∑ m ∈ Finset.range (Fintype.card ι + 1),
        ((Fintype.card ι).choose m : ℝ) * (p : ℝ) ^ m *
          (1 - (p : ℝ)) ^ (Fintype.card ι - m) * (uniformSetMeasure ι m).real A := by
  rw [measureReal_def, setBernoulli_univ_apply_eq_sum_uniformSetMeasure, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [measureReal_def]
  · intro m hm
    have hm_le : m ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have : IsProbabilityMeasure (uniformSetMeasure ι m) :=
      isProbabilityMeasure_uniformSetMeasure hm_le
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.coe_ne_top))
        (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      (measure_ne_top _ _)

/-- Under `setBer(Set.univ, p)` on a finite ground type `ι`, the cardinality `Set.ncard` has
the binomial law `Bin(Fintype.card ι, p)`. -/
theorem hasLaw_ncard_setBernoulli {ι : Type*} [Fintype ι] (p : unitInterval) :
    HasLaw (Set.ncard : Set ι → ℕ) Bin(Fintype.card ι, p) setBer((Set.univ : Set ι), p) := by
  simpa only [Finset.coe_univ, Set.inter_univ, Finset.card_univ] using
    hasLaw_ncard_inter_setBernoulli p (Set.subset_univ ((Finset.univ : Finset ι) : Set ι))

end UniformSubsetMeasure

/-! ### 2. Convex properties of subsets and Janson–Łuczak–Ruciński equivalence -/

section ConvexPropertiesAndJLR

/-- A family `P : Set (Set ι)` of subsets is a **convex property** (order-convex in the inclusion
order) if whenever `A ⊆ B ⊆ C` with `A ∈ P` and `C ∈ P`, one also has `B ∈ P`. -/
def IsConvexProperty {ι : Type*} (P : Set (Set ι)) : Prop :=
  ∀ ⦃A B C : Set ι⦄, A ⊆ B → B ⊆ C → A ∈ P → C ∈ P → B ∈ P

/-- Definitional unfolding of `ProbabilityTheory.IsConvexProperty`. -/
theorem isConvexProperty_def {ι : Type*} (P : Set (Set ι)) :
    IsConvexProperty P = ∀ ⦃A B C : Set ι⦄, A ⊆ B → B ⊆ C → A ∈ P → C ∈ P → B ∈ P := rfl

@[simp, grind =]
theorem isConvexProperty_iff {ι : Type*} {P : Set (Set ι)} :
    IsConvexProperty P ↔ ∀ ⦃A B C : Set ι⦄, A ⊆ B → B ⊆ C → A ∈ P → C ∈ P → B ∈ P := Iff.rfl

/-- The intersection of two convex subset properties is convex. -/
theorem IsConvexProperty.inter {ι : Type*} {P Q : Set (Set ι)}
    (hP : IsConvexProperty P) (hQ : IsConvexProperty Q) :
    IsConvexProperty (P ∩ Q) :=
  fun _ _ _ hAB hBC hA hC ↦ ⟨hP hAB hBC hA.1 hC.1, hQ hAB hBC hA.2 hC.2⟩

/-- Every upper-closed (increasing) subset property is convex. -/
theorem isConvexProperty_of_isUpperSet {ι : Type*} {U : Set (Set ι)} (hU : IsUpperSet U) :
    IsConvexProperty U :=
  fun _ _ _ hAB _ hA _ ↦ hU hAB hA

/-- Every lower-closed (decreasing) subset property is convex. -/
theorem isConvexProperty_of_isLowerSet {ι : Type*} {L : Set (Set ι)} (hL : IsLowerSet L) :
    IsConvexProperty L :=
  fun _ _ _ _ hBC _ hC ↦ hL hBC hC

/-- Characterization of convex subset properties: `P` is convex if and only if it is the
intersection `U ∩ L` of an upper set `U` and a lower set `L`. -/
theorem isConvexProperty_iff_exists_isUpperSet_isLowerSet {ι : Type*} {P : Set (Set ι)} :
    IsConvexProperty P ↔
      ∃ U L : Set (Set ι), IsUpperSet U ∧ IsLowerSet L ∧ P = U ∩ L := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · refine ⟨{B : Set ι | ∃ A ∈ P, A ⊆ B}, {B : Set ι | ∃ C ∈ P, B ⊆ C}, ?_, ?_, ?_⟩
    · rintro B₁ B₂ hB ⟨A, hA, hAB₁⟩
      exact ⟨A, hA, hAB₁.trans hB⟩
    · rintro B₁ B₂ hB ⟨C, hC, hB₁C⟩
      exact ⟨C, hC, hB.trans hB₁C⟩
    · ext B
      refine ⟨fun hB ↦ ⟨⟨B, hB, subset_rfl⟩, ⟨B, hB, subset_rfl⟩⟩, ?_⟩
      rintro ⟨⟨A, hA, hAB⟩, ⟨C, hC, hBC⟩⟩
      exact hP hAB hBC hA hC
  · rintro ⟨U, L, hU, hL, rfl⟩
    exact (isConvexProperty_of_isUpperSet hU).inter (isConvexProperty_of_isLowerSet hL)

private lemma uniformSetMeasure_real_succ_ge_of_isUpperSet {ι : Type*} [Fintype ι]
    {U : Set (Set ι)} (hU : IsUpperSet U) {m : ℕ} (hm : m < Fintype.card ι) :
    (uniformSetMeasure ι m).real U ≤ (uniformSetMeasure ι (m + 1)).real U := by
  classical
  let F : ℕ → Finset (Finset ι) :=
    fun k ↦ ((Finset.univ : Finset ι).powersetCard k).filter fun S ↦ (S : Set ι) ∈ U
  have hF_card : ∀ k : ℕ, #(F k) = {S ∈ U | S.ncard = k}.ncard := fun k ↦ by
    have hfin : {S ∈ U | S.ncard = k}.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_bij (fun S _ ↦ (S : Set ι)) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun T hT ↦ ?_)
    · simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [hfin.mem_toFinset]
      exact ⟨hS.2, by rw [Set.ncard_coe_finset, hS.1]⟩
    · exact Finset.coe_injective h
    · rw [hfin.mem_toFinset] at hT
      refine ⟨(Set.toFinite T).toFinset, ?_, Set.Finite.coe_toFinset _⟩
      simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.Finite.coe_toFinset]
      exact ⟨by rw [← Set.ncard_eq_toFinset_card T (Set.toFinite T), hT.2], hT.1⟩
  let P : Finset (Σ _ : Finset ι, ι) := (F m).sigma fun S ↦ Finset.univ \ S
  let Q : Finset (Σ _ : Finset ι, ι) := (F (m + 1)).sigma fun T ↦ T
  have hPQ : #P ≤ #Q := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ,
        true_and, F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ] at hp ⊢
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self p.2 p.1⟩
      · rw [Finset.card_insert_of_notMem hp.2, hp.1.1]
      · exact hU (Finset.coe_subset.mpr (Finset.subset_insert p.2 p.1)) hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hp₁ hp₂
      have hx : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have hS_ins : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst heq
      have hS : p₁.1 = p₂.1 := by
        have h1 := congrArg (fun S ↦ S.erase p₁.2) hS_ins
        rw [Finset.erase_insert hp₁.2, hx, Finset.erase_insert hp₂.2] at h1
        exact h1
      cases p₁; cases p₂; cases hS; cases hx; rfl
  have hP_card : #P = #(F m) * (Fintype.card ι - m) := by
    rw [Finset.card_sigma]
    have hconst : ∀ S ∈ F m, #(Finset.univ \ S) = Fintype.card ι - m := fun S hS ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hQ_card : #Q = #(F (m + 1)) * (m + 1) := by
    rw [Finset.card_sigma]
    have hconst : ∀ T ∈ F (m + 1), #T = m + 1 := fun T hT ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      exact hT.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hnat : #(F m) * (Fintype.card ι - m) ≤ #(F (m + 1)) * (m + 1) := by
    rwa [← hP_card, ← hQ_card]
  have hchoose : (Fintype.card ι).choose (m + 1) * (m + 1) =
      (Fintype.card ι).choose m * (Fintype.card ι - m) :=
    Nat.choose_succ_right_eq (Fintype.card ι) m
  have hcross : #(F m) * (Fintype.card ι).choose (m + 1) ≤
      #(F (m + 1)) * (Fintype.card ι).choose m := by
    have hmul : (#(F m) * (Fintype.card ι).choose (m + 1)) * (m + 1) ≤
        (#(F (m + 1)) * (Fintype.card ι).choose m) * (m + 1) := by
      calc
        (#(F m) * (Fintype.card ι).choose (m + 1)) * (m + 1)
          = #(F m) * ((Fintype.card ι).choose (m + 1) * (m + 1)) := by ring
        _ = #(F m) * ((Fintype.card ι).choose m * (Fintype.card ι - m)) := by rw [hchoose]
        _ = (#(F m) * (Fintype.card ι - m)) * (Fintype.card ι).choose m := by ring
        _ ≤ (#(F (m + 1)) * (m + 1)) * (Fintype.card ι).choose m := Nat.mul_le_mul_right _ hnat
        _ = (#(F (m + 1)) * (Fintype.card ι).choose m) * (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)
  rw [uniformSetMeasure_real_apply, uniformSetMeasure_real_apply, ← hF_card m,
    ← hF_card (m + 1)]
  have hc1 : (0 : ℝ) < ((Fintype.card ι).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm.le)
  have hc2 : (0 : ℝ) < ((Fintype.card ι).choose (m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [div_le_div_iff₀ hc1 hc2]
  exact_mod_cast hcross

/-- **Layer monotonicity for upper-closed properties**: on a finite ground type `ι`, if `U` is an
upper set and `m₁ ≤ m₂ ≤ Fintype.card ι`, then
`(uniformSetMeasure ι m₁).real U ≤ (uniformSetMeasure ι m₂).real U`. -/
theorem uniformSetMeasure_real_mono_of_isUpperSet {ι : Type*} [Fintype ι]
    {U : Set (Set ι)} (hU : IsUpperSet U) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ Fintype.card ι) :
    (uniformSetMeasure ι m₁).real U ≤ (uniformSetMeasure ι m₂).real U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := uniformSetMeasure_real_succ_ge_of_isUpperSet hU (m := m₁ + d) (by omega)
    exact (ih (by omega) (by omega)).trans hstep

/-- **Layer antitonicity for lower-closed properties**: on a finite ground type `ι`, if `L` is a
lower set and `m₁ ≤ m₂ ≤ Fintype.card ι`, then
`(uniformSetMeasure ι m₂).real L ≤ (uniformSetMeasure ι m₁).real L`. -/
theorem uniformSetMeasure_real_anti_of_isLowerSet {ι : Type*} [Fintype ι]
    {L : Set (Set ι)} (hL : IsLowerSet L) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ Fintype.card ι) :
    (uniformSetMeasure ι m₂).real L ≤ (uniformSetMeasure ι m₁).real L := by
  have hup := uniformSetMeasure_real_mono_of_isUpperSet hL.compl hm hm₂
  rw [uniformSetMeasure_real_compl (hm.trans hm₂), uniformSetMeasure_real_compl hm₂] at hup
  linarith

private lemma binomial_real_ge_eq_sum (N m : ℕ) (p : unitInterval) :
    Bin(N, p).real {k : ℕ | m ≤ k} =
      ∑ k ∈ Finset.Icc m N,
        (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) := by
  have hnull : Bin(N, p) ({k : ℕ | m ≤ k} \ (Finset.Icc m N : Set ℕ)) = 0 := by
    refine measure_mono_null (fun k hk ↦ ?_) (ae_iff.mp (ae_le_of_hasLaw_binomial HasLaw.id))
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, not_and,
      not_le, id_eq] at hk ⊢
    exact hk.2 hk.1
  have heq : Bin(N, p).real {k : ℕ | m ≤ k} = Bin(N, p).real (Finset.Icc m N : Set ℕ) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact (measure_eq_measure_of_null_sdiff (fun k hk ↦ (Finset.mem_Icc.mp hk).1) hnull).symm
  rw [heq]
  have hU : (Finset.Icc m N : Set ℕ) = ⋃ k ∈ Finset.Icc m N, ({k} : Set ℕ) := by ext k; simp
  have hdisj : (Finset.Icc m N : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hU, measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
  simp_rw [binomial_real_singleton]

/-- **Binomial-to-uniform comparison for upper sets**: if `U` is an upper set on a finite type `ι`
and `m ≤ Fintype.card ι`, then
`Bin(Fintype.card ι, p).real {k | k ≤ m} * (uniformSetMeasure ι m).real Uᶜ ≤
  (setBer(Set.univ, p)).real Uᶜ`. -/
theorem uniformSetMeasure_real_compl_mul_binomial_le_of_isUpperSet {ι : Type*} [Fintype ι]
    {U : Set (Set ι)} (hU : IsUpperSet U) {m : ℕ} (hm : m ≤ Fintype.card ι) (p : unitInterval) :
    Bin(Fintype.card ι, p).real {k : ℕ | k ≤ m} * (uniformSetMeasure ι m).real Uᶜ ≤
      (setBer((Set.univ : Set ι), p)).real Uᶜ := by
  rw [setBernoulli_univ_real_apply_eq_sum_uniformSetMeasure,
    show ({k : ℕ | k ≤ m} : Set ℕ) = Set.Iic m from rfl, binomial_real_Iic_eq_sum, Finset.sum_mul]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (Fintype.card ι + 1) :=
    Finset.range_mono (Nat.succ_le_succ hm)
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left
      (uniformSetMeasure_real_anti_of_isLowerSet hU.compl hkm hm) binomial_nonneg
  · intro _ _ _
    exact mul_nonneg binomial_nonneg measureReal_nonneg

/-- **Binomial-to-uniform comparison for lower sets**: if `L` is a lower set on a finite type `ι`
and `m ≤ Fintype.card ι`, then
`Bin(Fintype.card ι, p).real {k | m ≤ k} * (uniformSetMeasure ι m).real Lᶜ ≤
  (setBer(Set.univ, p)).real Lᶜ`. -/
theorem uniformSetMeasure_real_compl_mul_binomial_le_of_isLowerSet {ι : Type*} [Fintype ι]
    {L : Set (Set ι)} (hL : IsLowerSet L) {m : ℕ} (_hm : m ≤ Fintype.card ι) (p : unitInterval) :
    Bin(Fintype.card ι, p).real {k : ℕ | m ≤ k} * (uniformSetMeasure ι m).real Lᶜ ≤
      (setBer((Set.univ : Set ι), p)).real Lᶜ := by
  rw [setBernoulli_univ_real_apply_eq_sum_uniformSetMeasure, binomial_real_ge_eq_sum,
    Finset.sum_mul]
  have hsub : Finset.Icc m (Fintype.card ι) ⊆ Finset.range (Fintype.card ι + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have ⟨hmk, hkN⟩ := Finset.mem_Icc.mp hk
    exact mul_le_mul_of_nonneg_left
      (uniformSetMeasure_real_mono_of_isUpperSet hL.compl hmk hkN) binomial_nonneg
  · intro _ _ _
    exact mul_nonneg binomial_nonneg measureReal_nonneg

/-- **Janson–Łuczak–Ruciński convex property comparison**: for any convex property `P` on a finite
type `ι`, `m ≤ Fintype.card ι`, and parameters `p₁, p₂ : unitInterval` with strictly positive
lower and upper binomial tail probabilities at `m`,
`(uniformSetMeasure ι m).real Pᶜ ≤
  (setBer(Set.univ, p₁)).real Pᶜ / Bin(Fintype.card ι, p₁).real {k | k ≤ m} +
  (setBer(Set.univ, p₂)).real Pᶜ / Bin(Fintype.card ι, p₂).real {k | m ≤ k}`. -/
theorem uniformSetMeasure_real_compl_le_of_isConvexProperty {ι : Type*} [Fintype ι]
    {P : Set (Set ι)} (hP : IsConvexProperty P) {m : ℕ} (hm : m ≤ Fintype.card ι)
    {p₁ p₂ : unitInterval}
    (hp₁ : 0 < Bin(Fintype.card ι, p₁).real {k : ℕ | k ≤ m})
    (hp₂ : 0 < Bin(Fintype.card ι, p₂).real {k : ℕ | m ≤ k}) :
    (uniformSetMeasure ι m).real Pᶜ ≤
      (setBer((Set.univ : Set ι), p₁)).real Pᶜ / Bin(Fintype.card ι, p₁).real {k : ℕ | k ≤ m} +
      (setBer((Set.univ : Set ι), p₂)).real Pᶜ / Bin(Fintype.card ι, p₂).real {k : ℕ | m ≤ k} := by
  obtain ⟨U, L, hU, hL, rfl⟩ := isConvexProperty_iff_exists_isUpperSet_isLowerSet.mp hP
  have h1 : (uniformSetMeasure ι m).real Uᶜ ≤
      (setBer((Set.univ : Set ι), p₁)).real (U ∩ L)ᶜ /
        Bin(Fintype.card ι, p₁).real {k : ℕ | k ≤ m} := by
    rw [le_div_iff₀' hp₁]
    exact (uniformSetMeasure_real_compl_mul_binomial_le_of_isUpperSet hU hm p₁).trans
      (measureReal_mono (Set.compl_subset_compl.mpr Set.inter_subset_left))
  have h2 : (uniformSetMeasure ι m).real Lᶜ ≤
      (setBer((Set.univ : Set ι), p₂)).real (U ∩ L)ᶜ /
        Bin(Fintype.card ι, p₂).real {k : ℕ | m ≤ k} := by
    rw [le_div_iff₀' hp₂]
    exact (uniformSetMeasure_real_compl_mul_binomial_le_of_isLowerSet hL hm p₂).trans
      (measureReal_mono (Set.compl_subset_compl.mpr Set.inter_subset_right))
  calc
    (uniformSetMeasure ι m).real (U ∩ L)ᶜ
      = (uniformSetMeasure ι m).real (Uᶜ ∪ Lᶜ) := by rw [Set.compl_inter]
    _ ≤ (uniformSetMeasure ι m).real Uᶜ + (uniformSetMeasure ι m).real Lᶜ :=
        measureReal_union_le Uᶜ Lᶜ
    _ ≤ _ := add_le_add h1 h2

private lemma binomial_real_gt_le_var_div_sq {N : ℕ} (p : unitInterval) {c : ℝ} (hc : 0 < c) :
    Bin(N, p).real {k : ℕ | c ≤ |(k : ℝ) - (p : ℝ) * N|} ≤
      (p : ℝ) * (1 - (p : ℝ)) * N / c ^ 2 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmeas : MeasurableSet {x : ℝ | c ≤ |x - (p : ℝ) * N|} :=
    isClosed_Ici.measurableSet.preimage
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  rw [hcast.measureReal_eq (p := fun x : ℝ ↦ c ≤ |x - (p : ℝ) * N|) hmeas]
  have hmem : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, N, p) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, N, p))),
    TauCeti.Probability.variance_id_map_cast_binomial] at hcheb
  have hnn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) * N / c ^ 2 := by
    have : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    positivity
  rw [measureReal_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

/-- **Explicit Chebyshev lower-tail bound for `Bin(N, p)`**: for `1 ≤ m ≤ N` and any
`p : unitInterval` whose mean `(p : ℝ) * N` satisfies
`(p : ℝ) * N ≤ max 0 ((m : ℝ) - 3 * Real.sqrt m)`, one has
`(1 / 2 : ℝ) ≤ Bin(N, p).real {k : ℕ | k ≤ m}`. -/
theorem half_le_binomial_real_le_of_mean_le {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {p : unitInterval} (hp : (p : ℝ) * N ≤ max 0 ((m : ℝ) - 3 * Real.sqrt m)) :
    (1 / 2 : ℝ) ≤ Bin(N, p).real {k : ℕ | k ≤ m} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hm1.trans hmN)
  by_cases hcase : (m : ℝ) - 3 * Real.sqrt m ≤ 0
  · rw [max_eq_left hcase] at hp
    have hp0 : (p : ℝ) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hp hN_pos) (unitInterval.nonneg p)
    have h0 : Bin(N, p).real {0} ≤ Bin(N, p).real {k : ℕ | k ≤ m} :=
      measureReal_mono (Set.singleton_subset_iff.mpr (Nat.zero_le m))
    rw [binomial_real_zero, hp0, sub_zero, one_pow] at h0; linarith
  · push Not at hcase
    rw [max_eq_right hcase.le] at hp
    set μ : ℝ := (p : ℝ) * N
    set c : ℝ := (m : ℝ) - μ
    have hc_ge : 3 * Real.sqrt m ≤ c := by dsimp only [c, μ]; linarith
    have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
    have hcompl := probReal_compl_eq_one_sub (μ := Bin(N, p)) (s := {k : ℕ | k ≤ m}) .of_discrete
    rw [show ({k : ℕ | k ≤ m} : Set ℕ)ᶜ = {k : ℕ | m < k} by ext k; simp] at hcompl
    have hsub : {k : ℕ | m < k} ⊆ {k : ℕ | c ≤ |(k : ℝ) - μ|} := fun k hk ↦
      (show c ≤ (k : ℝ) - μ by have : (m : ℝ) < k := Nat.cast_lt.mpr hk; dsimp only [c]; linarith)
        |>.trans (le_abs_self _)
    have hvar : (p : ℝ) * (1 - (p : ℝ)) * N ≤ m := by
      have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
      have h1 : (p : ℝ) * (1 - (p : ℝ)) * N ≤ μ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hN_pos.le
      linarith
    have hcsq : 9 * (m : ℝ) ≤ c ^ 2 := by
      have hsq : (3 * Real.sqrt m) ^ 2 = 9 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      nlinarith [Real.sqrt_nonneg m]
    have htail : Bin(N, p).real {k : ℕ | m < k} ≤ 1 / 2 := calc
      Bin(N, p).real {k : ℕ | m < k}
        ≤ Bin(N, p).real {k : ℕ | c ≤ |(k : ℝ) - μ|} := measureReal_mono hsub
      _ ≤ (p : ℝ) * (1 - (p : ℝ)) * N / c ^ 2 := binomial_real_gt_le_var_div_sq p hc_pos
      _ ≤ (m : ℝ) / (9 * (m : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (by positivity)]; nlinarith
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- **Explicit Chebyshev upper-tail bound for `Bin(N, p)`**: for `1 ≤ m ≤ N` and any
`p : unitInterval` whose mean `(p : ℝ) * N` satisfies
`min (N : ℝ) ((m : ℝ) + 3 * Real.sqrt m) ≤ (p : ℝ) * N`, one has
`(1 / 2 : ℝ) ≤ Bin(N, p).real {k : ℕ | m ≤ k}`. -/
theorem half_le_binomial_real_ge_of_mean_ge {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {p : unitInterval} (hp : min (N : ℝ) ((m : ℝ) + 3 * Real.sqrt m) ≤ (p : ℝ) * N) :
    (1 / 2 : ℝ) ≤ Bin(N, p).real {k : ℕ | m ≤ k} := by
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hm_pos : (0 : ℝ) < m := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hm1.trans hmN)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
  by_cases hcase : (N : ℝ) ≤ (m : ℝ) + 3 * Real.sqrt m
  · rw [min_eq_left hcase] at hp
    have hp1 : (p : ℝ) = 1 :=
      le_antisymm (unitInterval.le_one p) (le_of_mul_le_mul_right (by linarith) hN_pos)
    have hN : Bin(N, p).real {N} ≤ Bin(N, p).real {k : ℕ | m ≤ k} :=
      measureReal_mono (Set.singleton_subset_iff.mpr hmN)
    rw [binomial_real_self, hp1, one_pow] at hN; linarith
  · push Not at hcase
    rw [min_eq_right hcase.le] at hp
    set μ : ℝ := (p : ℝ) * N
    set c : ℝ := μ - (m : ℝ)
    have hc_ge : 3 * Real.sqrt m ≤ c := by dsimp only [c, μ]; linarith
    have hc_pos : 0 < c := by linarith
    have hcompl := probReal_compl_eq_one_sub (μ := Bin(N, p)) (s := {k : ℕ | m ≤ k}) .of_discrete
    rw [show ({k : ℕ | m ≤ k} : Set ℕ)ᶜ = {k : ℕ | k < m} by ext k; simp] at hcompl
    have hsub : {k : ℕ | k < m} ⊆ {k : ℕ | c ≤ |(k : ℝ) - μ|} := fun k hk ↦
      (show c ≤ -((k : ℝ) - μ) by
          have : (k : ℝ) < m := Nat.cast_lt.mpr hk; dsimp only [c]; linarith).trans (neg_le_abs _)
    have hvar : (p : ℝ) * (1 - (p : ℝ)) * N ≤ μ := by
      have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
      exact mul_le_mul_of_nonneg_right (by nlinarith) hN_pos.le
    have h2mu : 2 * μ ≤ c ^ 2 := by
      have hsq : (3 * Real.sqrt m) ^ 2 = 9 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
      have hcsq_m : 9 * (m : ℝ) ≤ c ^ 2 := by nlinarith
      have hcsq_c : 3 * c ≤ c ^ 2 := by nlinarith
      have hmu_eq : μ = (m : ℝ) + c := by dsimp only [c]; ring
      linarith
    have htail : Bin(N, p).real {k : ℕ | k < m} ≤ 1 / 2 := calc
      Bin(N, p).real {k : ℕ | k < m}
        ≤ Bin(N, p).real {k : ℕ | c ≤ |(k : ℝ) - μ|} := measureReal_mono hsub
      _ ≤ (p : ℝ) * (1 - (p : ℝ)) * N / c ^ 2 := binomial_real_gt_le_var_div_sq p hc_pos
      _ ≤ μ / c ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg c)
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) (by norm_num)]; linarith
    linarith

/-- **Factor-`2` Janson–Łuczak–Ruciński convex equivalence bound**: for a convex subset property
`P` on a finite type `ι`, `1 ≤ m ≤ Fintype.card ι`, and parameters `p₁, p₂ : unitInterval` with
`(p₁ : ℝ) * Fintype.card ι ≤ max 0 ((m : ℝ) - 3 * Real.sqrt m)` and
`min (Fintype.card ι : ℝ) ((m : ℝ) + 3 * Real.sqrt m) ≤ (p₂ : ℝ) * Fintype.card ι`,
`(uniformSetMeasure ι m).real Pᶜ ≤
  2 * (setBer(Set.univ, p₁)).real Pᶜ + 2 * (setBer(Set.univ, p₂)).real Pᶜ`. -/
theorem uniformSetMeasure_real_compl_le_two_mul_of_isConvexProperty {ι : Type*} [Fintype ι]
    {P : Set (Set ι)} (hP : IsConvexProperty P) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι)
    {p₁ p₂ : unitInterval}
    (hp₁ : (p₁ : ℝ) * Fintype.card ι ≤ max 0 ((m : ℝ) - 3 * Real.sqrt m))
    (hp₂ : min (Fintype.card ι : ℝ) ((m : ℝ) + 3 * Real.sqrt m) ≤ (p₂ : ℝ) * Fintype.card ι) :
    (uniformSetMeasure ι m).real Pᶜ ≤
      2 * (setBer((Set.univ : Set ι), p₁)).real Pᶜ +
      2 * (setBer((Set.univ : Set ι), p₂)).real Pᶜ := by
  have h1 := half_le_binomial_real_le_of_mean_le hm1 hmN hp₁
  have h2 := half_le_binomial_real_ge_of_mean_ge hm1 hmN hp₂
  have hbase := uniformSetMeasure_real_compl_le_of_isConvexProperty hP hmN
    (lt_of_lt_of_le (by norm_num) h1) (lt_of_lt_of_le (by norm_num) h2)
  have hd1 := div_le_div_of_nonneg_left
    (measureReal_nonneg (μ := setBer((Set.univ : Set ι), p₁)) (s := Pᶜ))
    (by norm_num : (0 : ℝ) < 1 / 2) h1
  have hd2 := div_le_div_of_nonneg_left
    (measureReal_nonneg (μ := setBer((Set.univ : Set ι), p₂)) (s := Pᶜ))
    (by norm_num : (0 : ℝ) < 1 / 2) h2
  linarith

end ConvexPropertiesAndJLR

/-! ### 3. Balls-into-bins uniform sampling -/

section BallsIntoBins

/-- **Binomial bin-load law**: when `n` balls are thrown independently and uniformly into a
nonempty finite set `B` of bins (governed by `uniformOn (Set.univ : Set (Fin n → B))`), the load
of any fixed bin `b : B` has the binomial law `Bin(n, (Fintype.card B)⁻¹)`. -/
theorem hasLaw_binLoad_uniformOn {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) (b : B) :
    HasLaw (fun ω : Fin n → B ↦ (Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card)
      Bin(n, ⟨(Fintype.card B : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
        inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)⟩)
      (uniformOn (Set.univ : Set (Fin n → B))) := by
  let p : unitInterval := ⟨(Fintype.card B : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)⟩
  let ν : Measure B := uniformOn (Set.univ : Set B)
  have hpi : uniformOn (Set.univ : Set (Fin n → B)) = Measure.pi (fun _ : Fin n ↦ ν) := by
    have huniv : (Set.univ : Set (Fin n → B)) = Set.univ.pi (fun _ : Fin n ↦ (Set.univ : Set B)) :=
      by ext ω; simp
    rw [huniv]
    exact uniformOn_pi
  let ind : B → ℕ := fun x ↦ if x = b then 1 else 0
  have hind_meas : Measurable ind := fun s _ ↦ (Set.toFinite _).measurableSet
  have hind_law : HasLaw ind Ber((1 : ℕ), 0, p) ν := by
    refine ⟨hind_meas.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply hind_meas (measurableSet_singleton k)]
    match k with
    | 0 =>
      have hpre : ind ⁻¹' {0} = ({b} : Set B)ᶜ := by ext x; simp [ind]
      rw [hpre, probReal_compl_eq_one_sub (measurableSet_singleton b),
        measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
      change 1 - (Fintype.card B : ℝ)⁻¹ = Ber((1 : ℕ), 0, p).real ({0} : Set ℕ)
      exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
        (by simp) rfl).symm
    | 1 =>
      have hpre : ind ⁻¹' {1} = {b} := by ext x; simp [ind]
      rw [hpre, measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
      change (Fintype.card B : ℝ)⁻¹ = Ber((1 : ℕ), 0, p).real ({1} : Set ℕ)
      exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
        rfl (by simp)).symm
    | k + 2 =>
      have hpre : ind ⁻¹' {k + 2} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, ind]
        by_cases hx : x = b <;> simp [hx]
      rw [hpre, measureReal_empty]
      exact (bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
        (by simp) (by simp)).symm
  have hindep : iIndepFun (fun (i : Fin n) (ω : Fin n → B) ↦ ind (ω i))
      (Measure.pi fun _ : Fin n ↦ ν) := by
    simpa [Function.comp_def] using
      (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hcoord : ∀ i : Fin n,
      HasLaw (fun ω : Fin n → B ↦ ind (ω i)) Ber((1 : ℕ), 0, p)
        (Measure.pi fun _ : Fin n ↦ ν) := fun i ↦
    hind_law.comp (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord
  have heq : (fun ω : Fin n → B ↦ ∑ i : Fin n, ind (ω i)) =
      (fun ω : Fin n → B ↦ (Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card) := by
    ext ω
    dsimp only [ind]
    rw [Finset.card_filter]
  rw [hpi]
  simpa only [heq, Fintype.card_fin] using hsum

/-- **Exact single-bin emptiness probability**: under uniform balls-into-bins sampling of `n`
balls into `B`, the probability that a fixed bin `b : B` receives no balls equals
`(1 - (Fintype.card B : ℝ)⁻¹) ^ n`. -/
theorem uniformOn_bin_empty_eq {B : Type*} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) (b : B) :
    (uniformOn (Set.univ : Set (Fin n → B))).real {ω : Fin n → B | ∀ i : Fin n, ω i ≠ b} =
      (1 - (Fintype.card B : ℝ)⁻¹) ^ n := by
  classical
  have hset : {ω : Fin n → B | ∀ i : Fin n, ω i ≠ b} =
      {ω : Fin n → B | (Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card = 0} := by
    ext ω
    simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rw [hset]
  have hlaw := hasLaw_binLoad_uniformOn n b
  rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
  exact binomial_real_zero n _

/-- **Exponential upper bound for single-bin emptiness**: under uniform balls-into-bins sampling
of `n` balls into `B`, the probability that bin `b` is empty is at most
`Real.exp (-(n : ℝ) / Fintype.card B)`. -/
theorem uniformOn_bin_empty_le {B : Type*} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) (b : B) :
    (uniformOn (Set.univ : Set (Fin n → B))).real {ω : Fin n → B | ∀ i : Fin n, ω i ≠ b} ≤
      Real.exp (-(n : ℝ) / Fintype.card B) := by
  rw [uniformOn_bin_empty_eq]
  have hnn : 0 ≤ 1 - (Fintype.card B : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos))
  have hstep : 1 - (Fintype.card B : ℝ)⁻¹ ≤ Real.exp (-(Fintype.card B : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(Fintype.card B : ℝ)⁻¹)]
  calc
    (1 - (Fintype.card B : ℝ)⁻¹) ^ n
      ≤ Real.exp (-(Fintype.card B : ℝ)⁻¹) ^ n := pow_le_pow_left₀ hnn hstep n
    _ = Real.exp (-(n : ℝ) / Fintype.card B) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma measureReal_exists_le_card_mul {Ω B : Type*} [MeasurableSpace Ω] [Fintype B]
    {μ : Measure Ω} {Q : B → Set Ω} {C : ℝ} (hQ : ∀ b : B, μ.real (Q b) ≤ C) :
    μ.real {ω : Ω | ∃ b : B, ω ∈ Q b} ≤ (Fintype.card B : ℝ) * C := by
  rw [show {ω : Ω | ∃ b : B, ω ∈ Q b} = ⋃ b ∈ (Finset.univ : Finset B), Q b by ext ω; simp]
  calc
    μ.real (⋃ b ∈ (Finset.univ : Finset B), Q b)
      ≤ ∑ b ∈ (Finset.univ : Finset B), μ.real (Q b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ (Finset.univ : Finset B), C := Finset.sum_le_sum fun b _ ↦ hQ b
    _ = (Fintype.card B : ℝ) * C := by simp

/-- **Union bound (power form) for existence of an empty bin**:
`(uniformOn Set.univ).real {ω | ∃ b : B, ∀ i, ω i ≠ b} ≤
  Fintype.card B * (1 - (Fintype.card B : ℝ)⁻¹) ^ n`. -/
theorem uniformOn_exists_empty_bin_le_pow {B : Type*} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) :
    (uniformOn (Set.univ : Set (Fin n → B))).real
        {ω : Fin n → B | ∃ b : B, ∀ i : Fin n, ω i ≠ b} ≤
      (Fintype.card B : ℝ) * (1 - (Fintype.card B : ℝ)⁻¹) ^ n :=
  measureReal_exists_le_card_mul (Q := fun b ↦ {ω : Fin n → B | ∀ i : Fin n, ω i ≠ b})
    fun b ↦ (uniformOn_bin_empty_eq n b).le

/-- **Union bound (exponential form) for existence of an empty bin**:
`(uniformOn Set.univ).real {ω | ∃ b : B, ∀ i, ω i ≠ b} ≤
  Fintype.card B * Real.exp (-(n : ℝ) / Fintype.card B)`. -/
theorem uniformOn_exists_empty_bin_le {B : Type*} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) :
    (uniformOn (Set.univ : Set (Fin n → B))).real
        {ω : Fin n → B | ∃ b : B, ∀ i : Fin n, ω i ≠ b} ≤
      (Fintype.card B : ℝ) * Real.exp (-(n : ℝ) / Fintype.card B) :=
  measureReal_exists_le_card_mul (Q := fun b ↦ {ω : Fin n → B | ∀ i : Fin n, ω i ≠ b})
    fun b ↦ uniformOn_bin_empty_le n b

/-- Closed-form exponential identity at `bennettRate 2`: for every `m : ℝ`,
`Real.exp (-m * bennettRate 2) = (Real.exp 2 / 27) ^ m`. -/
theorem exp_neg_mul_bennettRate_two (m : ℝ) :
    Real.exp (-m * bennettRate 2) = (Real.exp 2 / 27) ^ m := by
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_div (Real.exp_pos 2).ne' (by norm_num), Real.log_exp, bennettRate_def]
  have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [show (1 : ℝ) + 2 = 3 by norm_num, h27]
  ring

/-- **Single-bin Chernoff bound at factor `3`**: under uniform balls-into-bins sampling of `n`
balls into `B`, the probability that a fixed bin `b` has load at least `3 * (n / Fintype.card B)`
is at most `(Real.exp 2 / 27) ^ ((n : ℝ) / Fintype.card B)`. -/
theorem uniformOn_binLoad_ge_three_mul_le {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) (b : B) :
    (uniformOn (Set.univ : Set (Fin n → B))).real
        {ω : Fin n → B |
          3 * ((n : ℝ) / Fintype.card B) ≤
            ((Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card : ℝ)} ≤
      (Real.exp 2 / 27) ^ ((n : ℝ) / Fintype.card B) := by
  have hchernoff :=
    measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
      (hasLaw_binLoad_uniformOn n b) (by norm_num : (0 : ℝ) ≤ 2)
  have hmean : ((Fintype.card B : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) / Fintype.card B :=
    (div_eq_inv_mul _ _).symm
  have h12 : (1 : ℝ) + 2 = 3 := by norm_num
  simpa only [hmean, h12, exp_neg_mul_bennettRate_two] using hchernoff

/-- **Maximum-load Chernoff union bound at factor `3`**: under uniform balls-into-bins sampling of
`n` balls into `B`, the probability that some bin has load at least `3 * (n / Fintype.card B)` is
at most `(Fintype.card B : ℝ) * (Real.exp 2 / 27) ^ ((n : ℝ) / Fintype.card B)`. -/
theorem uniformOn_exists_binLoad_ge_three_mul_le {B : Type*} [Fintype B] [Nonempty B]
    [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B] (n : ℕ) :
    (uniformOn (Set.univ : Set (Fin n → B))).real
        {ω : Fin n → B |
          ∃ b : B, 3 * ((n : ℝ) / Fintype.card B) ≤
            ((Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card : ℝ)} ≤
      (Fintype.card B : ℝ) * (Real.exp 2 / 27) ^ ((n : ℝ) / Fintype.card B) :=
  measureReal_exists_le_card_mul
    (Q := fun b ↦ {ω : Fin n → B |
      3 * ((n : ℝ) / Fintype.card B) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ ω i = b)).card : ℝ)})
    fun b ↦ uniformOn_binLoad_ge_three_mul_le n b

end BallsIntoBins

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- **Concrete `Fin 3` witness** for a strictly convex subset property (neither upper-closed nor
lower-closed), the exact binomial mixture identity at `p = 1 / 2`, and the nontrivial
Janson–Łuczak–Ruciński comparison inequality at `m = 1` with positive uniform failure mass `2 / 3`.
-/
theorem exists_fin3_convexProperty_jlr_witness :
    ∃ (P : Set (Set (Fin 3))) (p : unitInterval),
      IsConvexProperty P ∧ ¬ IsUpperSet P ∧ ¬ IsLowerSet P ∧
      (uniformSetMeasure (Fin 3) 1).real Pᶜ = 2 / 3 ∧
      (setBer((Set.univ : Set (Fin 3)), p)).real Pᶜ = 5 / 8 ∧
      0 < Bin(Fintype.card (Fin 3), p).real {k : ℕ | k ≤ 1} ∧
      0 < Bin(Fintype.card (Fin 3), p).real {k : ℕ | 1 ≤ k} ∧
      (uniformSetMeasure (Fin 3) 1).real Pᶜ ≤
        (setBer((Set.univ : Set (Fin 3)), p)).real Pᶜ /
          Bin(Fintype.card (Fin 3), p).real {k : ℕ | k ≤ 1} +
        (setBer((Set.univ : Set (Fin 3)), p)).real Pᶜ /
          Bin(Fintype.card (Fin 3), p).real {k : ℕ | 1 ≤ k} := by
  let P : Set (Set (Fin 3)) := {S : Set (Fin 3) | (0 : Fin 3) ∈ S ∧ S.ncard ≤ 2}
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hconv : IsConvexProperty P :=
    (isConvexProperty_of_isUpperSet (U := {S : Set (Fin 3) | (0 : Fin 3) ∈ S})
      fun _ _ hAB hA ↦ hAB hA).inter
      (isConvexProperty_of_isLowerSet (L := {S : Set (Fin 3) | S.ncard ≤ 2})
        fun _ _ hAB hB ↦ (Set.ncard_le_ncard hAB (Set.toFinite _)).trans hB)
  have h0_mem : ({(0 : Fin 3)} : Set (Fin 3)) ∈ P := by simp [P]
  have hnot_up : ¬ IsUpperSet P := fun hup ↦ by
    have hcard : (Set.univ : Set (Fin 3)).ncard ≤ 2 := (hup (Set.subset_univ _) h0_mem).2
    simp [Set.ncard_univ] at hcard
  have hnot_lo : ¬ IsLowerSet P := fun hlo ↦ (hlo (Set.empty_subset _) h0_mem).1
  have hu0 : (uniformSetMeasure (Fin 3) 0).real Pᶜ = 1 := by
    rw [uniformSetMeasure_real_apply, show {S ∈ Pᶜ | S.ncard = 0} = {∅} by
      ext S; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.ncard_eq_zero (Set.toFinite S), P]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩,
      Set.ncard_singleton]; norm_num
  have hu1 : (uniformSetMeasure (Fin 3) 1).real Pᶜ = 2 / 3 := by
    rw [uniformSetMeasure_real_apply]
    have hset : {S ∈ Pᶜ | S.ncard = 1} = {{(1 : Fin 3)}, {(2 : Fin 3)}} := by
      ext S; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, P]
      refine ⟨fun ⟨hnot, hcard⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
        exact ⟨fun h ↦ by simp at h, Set.ncard_singleton _⟩⟩
      obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard
      fin_cases a
      · exact (hnot ⟨Set.mem_singleton 0, by simp⟩).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hne : ({(1 : Fin 3)} : Set (Fin 3)) ≠ {(2 : Fin 3)} := fun h ↦ by
      have : (1 : Fin 3) ∈ ({(2 : Fin 3)} : Set (Fin 3)) := h ▸ Set.mem_singleton 1; simp at this
    rw [hset, Set.ncard_pair hne]; norm_num
  have hu2 : (uniformSetMeasure (Fin 3) 2).real Pᶜ = 1 / 3 := by
    rw [uniformSetMeasure_real_apply]
    have hset : {S ∈ Pᶜ | S.ncard = 2} = {{(1 : Fin 3), (2 : Fin 3)}} := by
      ext S; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, P]
      refine ⟨fun ⟨hnot, hcard⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨fun h ↦ by simp at h, Set.ncard_pair (by decide)⟩⟩
      have h0 : (0 : Fin 3) ∉ S := fun h0 ↦ hnot ⟨h0, hcard.le⟩
      have hsub : S ⊆ {(1 : Fin 3), (2 : Fin 3)} := fun x hx ↦ by
        fin_cases x; exacts [(h0 hx).elim, by simp, by simp]
      exact Set.eq_of_subset_of_ncard_le hsub
        ((Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)).trans hcard.symm).le (Set.toFinite _)
    rw [hset, Set.ncard_singleton]; norm_num
  have hu3 : (uniformSetMeasure (Fin 3) 3).real Pᶜ = 1 := by
    rw [uniformSetMeasure_real_apply]
    have hset : {S ∈ Pᶜ | S.ncard = 3} = {Set.univ} := by
      ext S; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, P]
      refine ⟨fun ⟨_, hcard⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
        ((by simp [Set.ncard_univ] : (Set.univ : Set (Fin 3)).ncard = 3).trans hcard.symm).le
        (Set.toFinite _), fun h ↦ h ▸ ⟨fun hc ↦ by
          have := hc.2; simp [Set.ncard_univ] at this, by simp [Set.ncard_univ]⟩⟩
    rw [hset, Set.ncard_singleton]; norm_num
  have hmix : (setBer((Set.univ : Set (Fin 3)), p)).real Pᶜ = 5 / 8 := by
    rw [setBernoulli_univ_real_apply_eq_sum_uniformSetMeasure]
    simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hu0, hu1, hu2, hu3, p]; norm_num
  have hp1 : 0 < Bin(Fintype.card (Fin 3), p).real {k : ℕ | k ≤ 1} := by
    rw [show ({k : ℕ | k ≤ 1} : Set ℕ) = Set.Iic 1 from rfl, binomial_real_Iic_eq_sum]
    simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, p]; norm_num
  have hp2 : 0 < Bin(Fintype.card (Fin 3), p).real {k : ℕ | 1 ≤ k} := by
    rw [binomial_real_ge_eq_sum]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    simp only [Fintype.card_fin, hIcc, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton, p]; norm_num
  exact ⟨P, p, hconv, hnot_up, hnot_lo, hu1, hmix, hp1, hp2,
    uniformSetMeasure_real_compl_le_of_isConvexProperty hconv (by decide) hp1 hp2⟩

/-- **Negative witness for `IsConvexProperty`**: `{∅, Set.univ}` on `Fin 2` is not a convex
property, since `∅ ⊆ {0} ⊆ Set.univ` with `∅, Set.univ ∈ {∅, Set.univ}` while `{0}` is not. -/
theorem not_isConvexProperty_empty_univ_fin2 :
    ¬ IsConvexProperty ({(∅ : Set (Fin 2)), Set.univ} : Set (Set (Fin 2))) := fun hconv ↦ by
  rcases hconv (B := {(0 : Fin 2)}) (Set.empty_subset _) (Set.subset_univ _) (by simp) (by simp)
    with h0 | h1
  · have h := Set.mem_singleton (0 : Fin 2); rwa [h0] at h
  · have h : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := h1 ▸ Set.mem_univ (1 : Fin 2); simp at h

end Witnesses

end ProbabilityTheory
