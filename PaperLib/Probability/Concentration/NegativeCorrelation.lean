module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
public import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
public import TauCeti.Probability.Distributions.Uniform.Finite.Moments
public import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Finset.Powerset

/-!
# Negative Correlation and Multiplicative Chernoff Bounds

This module formalizes cylinder-event negative correlation for `{0, 1}`-valued random variables
(Panconesi and Srinivasan, 1997), establishes moment-generating function majorants and upper- and
lower-tail multiplicative Chernoff inequalities for sums of negatively correlated Boolean random
variables, and proves that coordinate indicators of a uniformly random fixed-size subset are
negatively correlated. All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsNegativelyCorrelatedBool`: cylinder-event negative correlation predicate
  `P {ω | ∀ i ∈ S, X i ω = b} ≤ ∏ i ∈ S, P {ω | X i ω = b}` for `b ∈ {0, 1}` and finite index
  subsets `S`.
- `ProbabilityTheory.isNegativelyCorrelatedBool_def`,
  `ProbabilityTheory.isNegativelyCorrelatedBool_iff`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_all_eq_one_le`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_all_eq_zero_le`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.comp_injective`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.mono_index`: definitional unfolding, Boolean
  projections, and index-map stability.
- `ProbabilityTheory.prod_one_add_mul_eq_sum_powerset`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.integral_prod_le_prod_integral`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.integral_prod_one_sub_le_prod_integral`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.mgf_sum_le_exp_mul_exp_sub_one`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.mgf_sum_neg_le_exp_neg_mul_one_sub_exp`:
  multilinear product expansion, product-of-expectations bounds, and positive/negative tilt
  Poissonian MGF majorants.
- `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_sum_ge_one_add_mul_le_exp_bennettRate`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_sum_ge_one_add_mul_le_exp`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_sum_le_one_sub_mul_le_exp_bennettRate`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.measureReal_sum_le_one_sub_mul_le_exp`,
  `ProbabilityTheory.IsNegativelyCorrelatedBool.panconesi_srinivasan_chernoff`:
  Bennett-rate and rational/quadratic upper- and lower-tail multiplicative Chernoff bounds for
  negatively correlated Boolean sums (Panconesi and Srinivasan, 1997, Theorem 3.2).
- `ProbabilityTheory.isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_indicator`,
  `ProbabilityTheory.uniformOn_powersetCard_card_inter_ge_one_add_mul_le_exp`,
  `ProbabilityTheory.uniformOn_powersetCard_card_inter_le_one_sub_mul_le_exp`:
  negative correlation, marginal expectation, and intersection-size tail bounds under uniform
  fixed-size subset sampling.
- `ProbabilityTheory.exists_nontrivial_negativelyCorrelatedBool_witness`:
  non-vacuity and strict negative-correlation witness on `1`-subsets of `Fin 2`.

## References

* Shi Li, Bundit Laekhanukit, *Polynomial Integrality Gap of Flow LP for Directed Steiner Tree*,
  arXiv:2110.13350 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory Finset

namespace ProbabilityTheory

/-! ### Cylinder-event negative correlation for Boolean random variables -/

section DefinitionAndAPI

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Cylinder-event negative correlation for `{0, 1}` random variables** (Panconesi and
Srinivasan, 1997): for every finite index set `S : Finset ι` and Boolean value `b : Bool`, the
joint probability that `X i = b` for all `i ∈ S` is at most the product of the marginal
probabilities `P {ω | X i ω = b}`. -/
def IsNegativelyCorrelatedBool (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ (S : Finset ι) (b : Bool),
    P.real {ω | ∀ i ∈ S, X i ω = if b then 1 else 0} ≤
      ∏ i ∈ S, P.real {ω | X i ω = if b then 1 else 0}

/-- Definitional unfolding of `ProbabilityTheory.IsNegativelyCorrelatedBool`. -/
lemma isNegativelyCorrelatedBool_def (P : Measure Ω) (X : ι → Ω → ℝ) :
    IsNegativelyCorrelatedBool P X =
      (∀ (S : Finset ι) (b : Bool),
        P.real {ω | ∀ i ∈ S, X i ω = if b then 1 else 0} ≤
          ∏ i ∈ S, P.real {ω | X i ω = if b then 1 else 0}) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsNegativelyCorrelatedBool` as a quantified cylinder
inequality. -/
@[simp, grind =]
lemma isNegativelyCorrelatedBool_iff {P : Measure Ω} {X : ι → Ω → ℝ} :
    IsNegativelyCorrelatedBool P X ↔
      ∀ (S : Finset ι) (b : Bool),
        P.real {ω | ∀ i ∈ S, X i ω = if b then 1 else 0} ≤
          ∏ i ∈ S, P.real {ω | X i ω = if b then 1 else 0} := by
  exact Iff.rfl

/-- Upper cylinder inequality (`b = true`) for negatively correlated Boolean variables. -/
theorem IsNegativelyCorrelatedBool.measureReal_all_eq_one_le {P : Measure Ω} {X : ι → Ω → ℝ}
    (hnc : IsNegativelyCorrelatedBool P X) (S : Finset ι) :
    P.real {ω | ∀ i ∈ S, X i ω = 1} ≤ ∏ i ∈ S, P.real {ω | X i ω = 1} := by
  simpa using hnc S true

/-- Lower cylinder inequality (`b = false`) for negatively correlated Boolean variables. -/
theorem IsNegativelyCorrelatedBool.measureReal_all_eq_zero_le {P : Measure Ω} {X : ι → Ω → ℝ}
    (hnc : IsNegativelyCorrelatedBool P X) (S : Finset ι) :
    P.real {ω | ∀ i ∈ S, X i ω = 0} ≤ ∏ i ∈ S, P.real {ω | X i ω = 0} := by
  simpa using hnc S false

/-- Reindexing a negatively correlated family along an injective map preserves negative
correlation. -/
theorem IsNegativelyCorrelatedBool.comp_injective {κ : Type*} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hnc : IsNegativelyCorrelatedBool P X) {f : κ → ι} (hf : Function.Injective f) :
    IsNegativelyCorrelatedBool P (fun k ω ↦ X (f k) ω) := by
  intro S b
  let emb : κ ↪ ι := ⟨f, hf⟩
  have hset :
      {ω | ∀ k ∈ S, X (f k) ω = if b then 1 else 0} =
        {ω | ∀ i ∈ S.map emb, X i ω = if b then 1 else 0} := by
    ext ω
    simp [emb]
  have hprod :
      (∏ i ∈ S.map emb, P.real {ω | X i ω = if b then 1 else 0}) =
        ∏ k ∈ S, P.real {ω | X (f k) ω = if b then 1 else 0} := by
    simp [emb]
  rw [hset, ← hprod]
  exact hnc (S.map emb) b

/-- Restricting a negatively correlated family to a subset of indices preserves negative
correlation. -/
theorem IsNegativelyCorrelatedBool.mono_index {P : Measure Ω} {X : ι → Ω → ℝ}
    (hnc : IsNegativelyCorrelatedBool P X) (s : Set ι) :
    IsNegativelyCorrelatedBool P (fun i : s ↦ X i) :=
  hnc.comp_injective Subtype.val_injective

end DefinitionAndAPI

/-! ### Multilinear product expansion and MGF bounds -/

section ProductAndMGF

/-- **Multilinear powerset expansion**: in any commutative ring `R`,
`∏ i ∈ s, (1 + a * x i) = ∑ S ∈ s.powerset, a ^ #S * ∏ i ∈ S, x i`. -/
theorem prod_one_add_mul_eq_sum_powerset {ι R : Type*} [CommRing R]
    (s : Finset ι) (a : R) (x : ι → R) :
    ∏ i ∈ s, (1 + a * x i) = ∑ S ∈ s.powerset, a ^ #S * ∏ i ∈ S, x i := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma integral_eq_measureReal_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) :
    P[f] = P.real {ω | f ω = 1} := by
  let f' := hf.mk f
  have hf'_meas : Measurable f' := hf.measurable_mk
  have hae : f =ᵐ[P] f' := hf.ae_eq_mk
  have hae_set : ({ω | f ω = 1} : Set Ω) =ᵐ[P] {ω | f' ω = 1} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae hae, measureReal_congr hae_set]
  have hf'_ind : f' =ᵐ[P] ({ω | f' ω = 1}).indicator (1 : Ω → ℝ) := by
    filter_upwards [hae] with ω hω
    by_cases h1 : f' ω = 1
    · simp [h1]
    · have h0 : f' ω = 0 := by
        rcases hf01 ω with h | h <;> simp_all
      simp [h0]
  rw [integral_congr_ae hf'_ind]
  exact integral_indicator_one (hf'_meas (measurableSet_singleton 1))

private lemma integral_nonneg_of_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) :
    0 ≤ P[f] := by
  rw [integral_eq_measureReal_eq_one hf hf01]
  exact measureReal_nonneg

private lemma integrable_of_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1) :
    Integrable f P := by
  refine Integrable.of_mem_Icc 0 1 hf (Filter.Eventually.of_forall fun ω ↦ ?_)
  rcases hf01 ω with h0 | h1 <;> constructor <;> linarith

private lemma aemeasurable_prod_of_mem {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {s S : Finset ι} (hSs : S ⊆ s)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) :
    AEMeasurable (∏ i ∈ S, X i) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact aemeasurable_const
  | insert a T ha ih =>
    have ha_s : a ∈ s := hSs (Finset.mem_insert_self a T)
    have hTs : T ⊆ s := Finset.Subset.trans (Finset.subset_insert a T) hSs
    have hprod : (∏ i ∈ insert a T, X i) = fun ω ↦ X a ω * (∏ i ∈ T, X i) ω := by
      ext ω; simp [Finset.prod_insert ha]
    rw [hprod]
    exact (hX a ha_s).mul (ih hTs)

private lemma prod_mem_zero_one {Ω ι : Type*} {X : ι → Ω → ℝ}
    {s S : Finset ι} (hSs : S ⊆ s) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    (∏ i ∈ S, X i) ω = 0 ∨ (∏ i ∈ S, X i) ω = 1 := by
  classical
  rw [Finset.prod_apply]
  by_cases hall : ∀ i ∈ S, X i ω = 1
  · right; exact Finset.prod_eq_one hall
  · left
    push Not at hall
    obtain ⟨i₀, hi₀S, hi₀_ne⟩ := hall
    have hi₀0 : X i₀ ω = 0 := (h01 i₀ (hSs hi₀S) ω).resolve_right hi₀_ne
    exact Finset.prod_eq_zero hi₀S hi₀0

private lemma prod_eq_one_iff {Ω ι : Type*} {X : ι → Ω → ℝ}
    {s S : Finset ι} (hSs : S ⊆ s) (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    (∏ i ∈ S, X i) ω = 1 ↔ ∀ i ∈ S, X i ω = 1 := by
  classical
  rw [Finset.prod_apply]
  refine ⟨fun hprod i hiS ↦ ?_, fun hall ↦ Finset.prod_eq_one hall⟩
  by_contra hne
  have hi0 : X i ω = 0 := (h01 i (hSs hiS) ω).resolve_right hne
  rw [Finset.prod_eq_zero hiS hi0] at hprod
  exact zero_ne_one hprod

private lemma integral_prod_eq_measureReal_all_eq_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {s S : Finset ι}
    (hSs : S ⊆ s) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    P[∏ i ∈ S, X i] = P.real {ω | ∀ i ∈ S, X i ω = 1} := by
  rw [integral_eq_measureReal_eq_one (aemeasurable_prod_of_mem hSs hX) (prod_mem_zero_one hSs h01)]
  congr 1
  ext ω
  exact prod_eq_one_iff hSs h01 ω

private lemma integrable_prod_of_zero_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s S : Finset ι}
    (hSs : S ⊆ s) (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    Integrable (∏ i ∈ S, X i) P :=
  integrable_of_zero_one (aemeasurable_prod_of_mem hSs hX) (prod_mem_zero_one hSs h01)

private lemma integrable_finset_sum_of_mem {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ T, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ T, f a ω) P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | insert a T ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a T)
    have hfT : ∀ b ∈ T, Integrable (f b) P := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum : (fun ω ↦ ∑ b ∈ insert a T, f b ω) = fun ω ↦ f a ω + ∑ b ∈ T, f b ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact hfa.add (ih hfT)

private lemma integral_finset_sum_eq {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (T : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ T, Integrable (f a) P) :
    ∫ ω, (∑ a ∈ T, f a ω) ∂P = ∑ a ∈ T, ∫ ω, f a ω ∂P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a T)
    have hfT : ∀ b ∈ T, Integrable (f b) P :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_of_mem T f hfT), ih hfT]

private lemma isNegativelyCorrelatedBool_one_sub {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} (hnc : IsNegativelyCorrelatedBool P X) :
    IsNegativelyCorrelatedBool P (fun i ω ↦ 1 - X i ω) := by
  intro S b
  have h1 : ∀ (i : ι) (ω : Ω),
      (1 - X i ω = if b then 1 else 0) ↔ (X i ω = if !b then 1 else 0) := by
    intro i ω
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hset :
      {ω | ∀ i ∈ S, 1 - X i ω = if b then 1 else 0} =
        {ω | ∀ i ∈ S, X i ω = if !b then 1 else 0} := by
    ext ω; simp [h1]
  have hprod :
      (∏ i ∈ S, P.real {ω | 1 - X i ω = if b then 1 else 0}) =
        ∏ i ∈ S, P.real {ω | X i ω = if !b then 1 else 0} := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ext ω; exact h1 i ω
  rw [hset, hprod]
  exact hnc S (!b)

private lemma integrable_exp_mul_sum_of_zero_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact aemeasurable_const
    | insert a s' ha ih =>
      have ha_s : a ∈ insert a s' := Finset.mem_insert_self a s'
      have hs' : ∀ i ∈ s', AEMeasurable (X i) P :=
        fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
      have h01' : ∀ i ∈ s', ∀ ω, X i ω = 0 ∨ X i ω = 1 :=
        fun i hi ↦ h01 i (Finset.mem_insert_of_mem hi)
      have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s', X i ω) = fun ω ↦ X a ω + ∑ i ∈ s', X i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [hsum_eq]
      exact (hX a ha_s).add (ih hs' h01')
  have hae : AEMeasurable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P :=
    Real.measurable_exp.comp_aemeasurable (hsum_meas.const_mul t)
  refine Integrable.of_bound hae.aestronglyMeasurable (Real.exp (|t| * (#s : ℝ))) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, X i ω := Finset.sum_nonneg fun i hi ↦ by
    rcases h01 i hi ω with h0 | h1 <;> linarith
  have hsum_le : ∑ i ∈ s, X i ω ≤ (#s : ℝ) := by
    calc
      ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        rcases h01 i hi ω with h0 | h1 <;> linarith
      _ = (#s : ℝ) := by simp
  calc
    t * ∑ i ∈ s, X i ω ≤ |t * ∑ i ∈ s, X i ω| := le_abs_self _
    _ = |t| * |∑ i ∈ s, X i ω| := abs_mul _ _
    _ = |t| * ∑ i ∈ s, X i ω := by rw [abs_of_nonneg hsum_nonneg]
    _ ≤ |t| * (#s : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

private lemma exp_mul_eq_one_add_of_zero_one {x : ℝ} (hx : x = 0 ∨ x = 1) (t : ℝ) :
    Real.exp (t * x) = 1 + (Real.exp t - 1) * x := by
  rcases hx with rfl | rfl <;> simp

section NegativelyCorrelatedMGF

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {s : Finset ι}

/-- **Product-of-expectations upper bound**: if `X` is negatively correlated on `(Ω, P)` and each
`X i` (`i ∈ s`) is a.e. measurable and `{0, 1}`-valued, then for every `S ⊆ s`,
`P[∏ i ∈ S, X i] ≤ ∏ i ∈ S, P[X i]`. -/
theorem IsNegativelyCorrelatedBool.integral_prod_le_prod_integral
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {S : Finset ι} (hSs : S ⊆ s) :
    P[∏ i ∈ S, X i] ≤ ∏ i ∈ S, P[X i] := by
  rw [integral_prod_eq_measureReal_all_eq_one hSs hX h01]
  refine (hnc.measureReal_all_eq_one_le S).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (integral_eq_measureReal_eq_one (hX i (hSs hi)) (h01 i (hSs hi))).symm

variable [IsProbabilityMeasure P]

/-- **Complementary product-of-expectations upper bound**: if `X` is negatively correlated on
`(Ω, P)` and each `X i` (`i ∈ s`) is a.e. measurable and `{0, 1}`-valued, then for every `S ⊆ s`,
`P[∏ i ∈ S, (1 - X i)] ≤ ∏ i ∈ S, (1 - P[X i])`. -/
theorem IsNegativelyCorrelatedBool.integral_prod_one_sub_le_prod_integral
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {S : Finset ι} (hSs : S ⊆ s) :
    P[∏ i ∈ S, (1 - X i)] ≤ ∏ i ∈ S, (1 - P[X i]) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ 1 - X i ω
  have hY : ∀ i ∈ s, AEMeasurable (Y i) P := fun i hi ↦ aemeasurable_const.sub (hX i hi)
  have hY01 : ∀ i ∈ s, ∀ ω, Y i ω = 0 ∨ Y i ω = 1 := fun i hi ω ↦ by
    rcases h01 i hi ω with h0 | h1
    · right; simp [Y, h0]
    · left; simp [Y, h1]
  have hprod_eq : (∏ i ∈ S, (1 - X i)) = ∏ i ∈ S, Y i := by
    ext ω; simp [Y]
  rw [hprod_eq]
  refine ((isNegativelyCorrelatedBool_one_sub hnc).integral_prod_le_prod_integral
    hY hY01 hSs).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hint : Integrable (X i) P := integrable_of_zero_one (hX i (hSs hi)) (h01 i (hSs hi))
  rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul]

/-- **Positive-tilt Poissonian MGF majorant**: for negatively correlated `{0, 1}` random
variables `(X i)_{i ∈ s}` and every `t ≥ 0`,
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤ exp ((∑ i ∈ s, P[X i]) * (exp t - 1))`. -/
theorem IsNegativelyCorrelatedBool.mgf_sum_le_exp_mul_exp_sub_one
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤
      Real.exp ((∑ i ∈ s, P[X i]) * (Real.exp t - 1)) := by
  have hexp_expand : ∀ ω,
      Real.exp (t * ∑ i ∈ s, X i ω) =
        ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω := by
    intro ω
    calc
      Real.exp (t * ∑ i ∈ s, X i ω) = Real.exp (∑ i ∈ s, t * X i ω) := by
        rw [Finset.mul_sum]
      _ = ∏ i ∈ s, Real.exp (t * X i ω) := Real.exp_sum _ _
      _ = ∏ i ∈ s, (1 + (Real.exp t - 1) * X i ω) :=
        Finset.prod_congr rfl fun i hi ↦ exp_mul_eq_one_add_of_zero_one (h01 i hi ω) t
      _ = ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * ∏ i ∈ S, X i ω :=
        prod_one_add_mul_eq_sum_powerset s (Real.exp t - 1) (fun i ↦ X i ω)
      _ = ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω := by
        simp [Finset.prod_apply]
  have hint_term : ∀ S ∈ s.powerset,
      Integrable (fun ω ↦ (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω) P := fun S hS ↦
    (integrable_prod_of_zero_one (Finset.mem_powerset.mp hS) hX h01).const_mul _
  have het : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  calc
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t
      = ∫ ω, (∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * (∏ i ∈ S, X i) ω) ∂P := by
        simp only [mgf, hexp_expand]
    _ = ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * P[∏ i ∈ S, X i] := by
        rw [integral_finset_sum_eq _ _ hint_term]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [integral_const_mul]
    _ ≤ ∑ S ∈ s.powerset, (Real.exp t - 1) ^ #S * ∏ i ∈ S, P[X i] := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (hnc.integral_prod_le_prod_integral hX h01 (Finset.mem_powerset.mp hS))
          (pow_nonneg het _)
    _ = ∏ i ∈ s, (1 + (Real.exp t - 1) * P[X i]) :=
        (prod_one_add_mul_eq_sum_powerset s (Real.exp t - 1) (fun i ↦ P[X i])).symm
    _ ≤ ∏ i ∈ s, Real.exp ((Real.exp t - 1) * P[X i]) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
        · have hint_i : 0 ≤ P[X i] := integral_nonneg_of_zero_one (hX i hi) (h01 i hi)
          positivity
        · linarith [Real.add_one_le_exp ((Real.exp t - 1) * P[X i])]
    _ = Real.exp (∑ i ∈ s, (Real.exp t - 1) * P[X i]) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ i ∈ s, P[X i]) * (Real.exp t - 1)) := by
        rw [← Finset.mul_sum, mul_comm]

/-- **Negative-tilt Poissonian MGF majorant**: for negatively correlated `{0, 1}` random
variables `(X i)_{i ∈ s}` and every `u ≥ 0`,
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u) ≤ exp (-(∑ i ∈ s, P[X i]) * (1 - exp (-u)))`. -/
theorem IsNegativelyCorrelatedBool.mgf_sum_neg_le_exp_neg_mul_one_sub_exp
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {u : ℝ} (hu : 0 ≤ u) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u) ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * (1 - Real.exp (-u))) := by
  have hexp_expand : ∀ ω,
      Real.exp (-u * ∑ i ∈ s, X i ω) =
        Real.exp (-u * (#s : ℝ)) *
          ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω := by
    intro ω
    have hsum_id : -u * ∑ i ∈ s, X i ω = -u * (#s : ℝ) + ∑ i ∈ s, u * (1 - X i ω) := by
      have h1 : ∑ i ∈ s, (1 - X i ω) = (#s : ℝ) - ∑ i ∈ s, X i ω := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← Finset.mul_sum, h1]
      ring
    calc
      Real.exp (-u * ∑ i ∈ s, X i ω)
        = Real.exp (-u * (#s : ℝ)) * Real.exp (∑ i ∈ s, u * (1 - X i ω)) := by
          rw [hsum_id, Real.exp_add]
      _ = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, Real.exp (u * (1 - X i ω)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - X i ω)) := by
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ exp_mul_eq_one_add_of_zero_one ?_ u
          rcases h01 i hi ω with h0 | h1
          · right; linarith
          · left; linarith
      _ = Real.exp (-u * (#s : ℝ)) *
            ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω := by
          congr 1
          simpa [Finset.prod_apply] using
            prod_one_add_mul_eq_sum_powerset s (Real.exp u - 1) (fun i ↦ 1 - X i ω)
  have hY : ∀ i ∈ s, AEMeasurable (fun ω ↦ 1 - X i ω) P :=
    fun i hi ↦ aemeasurable_const.sub (hX i hi)
  have hY01 : ∀ i ∈ s, ∀ ω, (1 - X i ω) = 0 ∨ (1 - X i ω) = 1 := fun i hi ω ↦ by
    rcases h01 i hi ω with h0 | h1
    · right; linarith
    · left; linarith
  have hint_term : ∀ S ∈ s.powerset,
      Integrable (fun ω ↦ (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω) P := fun S hS ↦
    (integrable_prod_of_zero_one (Finset.mem_powerset.mp hS) hY hY01).const_mul _
  have heu : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  have hprod_factor : ∀ i ∈ s,
      Real.exp (-u) * (1 + (Real.exp u - 1) * (1 - P[X i])) =
        1 - (1 - Real.exp (-u)) * P[X i] := fun i _ ↦ by
    calc
      Real.exp (-u) * (1 + (Real.exp u - 1) * (1 - P[X i]))
        = Real.exp (-u) + (Real.exp (-u) * Real.exp u - Real.exp (-u)) * (1 - P[X i]) := by ring
      _ = Real.exp (-u) + (1 - Real.exp (-u)) * (1 - P[X i]) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 - (1 - Real.exp (-u)) * P[X i] := by ring
  calc
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u)
      = Real.exp (-u * (#s : ℝ)) *
          ∫ ω, (∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * (∏ i ∈ S, (1 - X i)) ω) ∂P := by
        simp only [mgf, hexp_expand, integral_const_mul]
    _ = Real.exp (-u * (#s : ℝ)) *
          ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * P[∏ i ∈ S, (1 - X i)] := by
        congr 1
        rw [integral_finset_sum_eq _ _ hint_term]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [integral_const_mul]
    _ ≤ Real.exp (-u * (#s : ℝ)) *
          ∑ S ∈ s.powerset, (Real.exp u - 1) ^ #S * ∏ i ∈ S, (1 - P[X i]) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (hnc.integral_prod_one_sub_le_prod_integral hX h01 (Finset.mem_powerset.mp hS))
          (pow_nonneg heu _)
    _ = Real.exp (-u * (#s : ℝ)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - P[X i])) := by
        rw [← prod_one_add_mul_eq_sum_powerset]
    _ = (∏ _i ∈ s, Real.exp (-u)) * ∏ i ∈ s, (1 + (Real.exp u - 1) * (1 - P[X i])) := by
        rw [Finset.prod_const, ← exp_natCast_mul]
        congr 2; ring
    _ = ∏ i ∈ s, (Real.exp (-u) * (1 + (Real.exp u - 1) * (1 - P[X i]))) :=
        (Finset.prod_mul_distrib).symm
    _ = ∏ i ∈ s, (1 - (1 - Real.exp (-u)) * P[X i]) :=
        Finset.prod_congr rfl hprod_factor
    _ ≤ ∏ i ∈ s, Real.exp (-(1 - Real.exp (-u)) * P[X i]) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
        · have hint_i : Integrable (X i) P := integrable_of_zero_one (hX i hi) (h01 i hi)
          have hP0 : 0 ≤ P[X i] := integral_nonneg_of_zero_one (hX i hi) (h01 i hi)
          have hP1 : P[X i] ≤ 1 := by
            calc
              P[X i] ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono hint_i (integrable_const 1) fun ω ↦ by
                rcases h01 i hi ω with h0 | h1 <;> linarith
              _ = 1 := by simp
          have he0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
          have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
          nlinarith
        · linarith [Real.add_one_le_exp (-(1 - Real.exp (-u)) * P[X i])]
    _ = Real.exp (∑ i ∈ s, -(1 - Real.exp (-u)) * P[X i]) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ i ∈ s, P[X i]) * (1 - Real.exp (-u))) := by
        congr 1
        rw [← Finset.mul_sum]
        ring

end NegativelyCorrelatedMGF

end ProductAndMGF

/-! ### Panconesi--Srinivasan multiplicative Chernoff tail bounds -/

section ChernoffBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {s : Finset ι}

private lemma sum_integral_nonneg_of_zero_one
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    0 ≤ ∑ i ∈ s, P[X i] :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_zero_one (hX i hi) (h01 i hi)

variable [IsProbabilityMeasure P]

/-- **Upper-tail Bennett-rate Chernoff bound for negatively correlated Boolean sums**: for
`δ ≥ 0`, `P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, P[X i]) * bennettRate δ)`. -/
theorem IsNegativelyCorrelatedBool.measureReal_sum_ge_one_add_mul_le_exp_bennettRate
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * bennettRate δ) := by
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  calc
    P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * μ) ht (integrable_exp_mul_sum_of_zero_one hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
        gcongr; exact hnc.mgf_sum_le_exp_mul_exp_sub_one hX h01 ht
    _ = Real.exp (-μ * bennettRate δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [Real.exp_log h1d, bennettRate_def]; ring

/-- **Upper-tail Panconesi--Srinivasan multiplicative Chernoff bound**: for negatively correlated
`{0, 1}` random variables `(X i)_{i ∈ s}` and every `δ ≥ 0`,
`P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + δ))`. -/
theorem IsNegativelyCorrelatedBool.measureReal_sum_ge_one_add_mul_le_exp
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + δ)) := by
  refine (hnc.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 hδ).trans ?_
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := sum_integral_nonneg_of_zero_one hX h01
  have hdiv : δ ^ 2 / (2 + δ) ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
  have hrate : δ ^ 2 / (2 + δ) ≤ bennettRate δ := hdiv.trans (bernstein_rate_le_bennettRate hδ)
  have hmul := mul_le_mul_of_nonneg_left hrate hμ
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * (δ ^ 2 / (2 + δ))) = -μ * δ ^ 2 / (2 + δ) := by ring
  linarith

/-- **Lower-tail Bennett-rate Chernoff bound for negatively correlated Boolean sums**: for
`δ ∈ [0, 1)`, `P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
  exp (-(∑ i ∈ s, P[X i]) * bennettRate (-δ))`. -/
theorem IsNegativelyCorrelatedBool.measureReal_sum_le_one_sub_mul_le_exp_bennettRate
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * bennettRate (-δ)) := by
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set u : ℝ := -Real.log (1 - δ)
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos h1d.le (by linarith))
  have hneg_u : -u ≤ 0 := neg_nonpos.mpr hu
  have hexp_neg_u : Real.exp (-u) = 1 - δ := by
    dsimp only [u]; rw [neg_neg, Real.exp_log h1d]
  calc
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ}
      ≤ Real.exp (-(-u) * ((1 - δ) * μ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-u) :=
        measure_le_le_exp_mul_mgf ((1 - δ) * μ) hneg_u
          (integrable_exp_mul_sum_of_zero_one hX h01 (-u))
    _ ≤ Real.exp (-(-u) * ((1 - δ) * μ)) * Real.exp (-μ * (1 - Real.exp (-u))) := by
        gcongr; exact hnc.mgf_sum_neg_le_exp_neg_mul_one_sub_exp hX h01 hu
    _ = Real.exp (-μ * bennettRate (-δ)) := by
        rw [← Real.exp_add]; congr 1
        rw [hexp_neg_u, bennettRate_def (-δ)]
        have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
        dsimp only [u]; rw [harg]; ring

/-- **Lower-tail Panconesi--Srinivasan multiplicative Chernoff bound**: for negatively correlated
`{0, 1}` random variables `(X i)_{i ∈ s}` and every `δ ≥ 0`,
`P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
  exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 2)`. -/
theorem IsNegativelyCorrelatedBool.measureReal_sum_le_one_sub_mul_le_exp
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 2) := by
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := sum_integral_nonneg_of_zero_one hX h01
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · refine (hnc.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX h01 hδ hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ hδ_lt) hμ
    refine Real.exp_le_exp.mpr ?_
    have halg : -(μ * (δ ^ 2 / 2)) = -μ * δ ^ 2 / 2 := by ring
    linarith
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    have hstep : ∀ k : ℕ,
        P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (-μ * (1 - Real.exp (-(k : ℝ)))) := fun k ↦ by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_nonpos : -(k : ℝ) ≤ 0 := neg_nonpos.mpr hk_nonneg
      calc
        P.real {ω | ∑ i ∈ s, X i ω ≤ 0}
          ≤ Real.exp (-(-(k : ℝ)) * 0) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-(k : ℝ)) :=
            measure_le_le_exp_mul_mgf 0 hk_nonpos
              (integrable_exp_mul_sum_of_zero_one hX h01 (-(k : ℝ)))
        _ ≤ 1 * Real.exp (-μ * (1 - Real.exp (-(k : ℝ)))) := by
            rw [mul_zero, Real.exp_zero]; gcongr
            exact hnc.mgf_sum_neg_le_exp_neg_mul_one_sub_exp hX h01 hk_nonneg
        _ = Real.exp (-μ * (1 - Real.exp (-(k : ℝ)))) := one_mul _
    have hexp0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlin : Filter.Tendsto (fun k : ℕ ↦ -μ * (1 - Real.exp (-(k : ℝ))))
        Filter.atTop (nhds (-μ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (-μ)
      rwa [show -μ * ((1 : ℝ) - 0) = -μ by ring] at h
    have hzero_le : P.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (-μ) :=
      ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
        (Filter.Eventually.of_forall hstep)
    exact hzero_le.trans (Real.exp_le_exp.mpr (by linarith))
  · rcases hμ.eq_or_lt with hμ0 | hμ_pos
    · rw [← hμ0]
      simp only [mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * μ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hμ_pos
      have hemp : {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hsum_nn : 0 ≤ ∑ i ∈ s, X i ω := Finset.sum_nonneg fun i hi ↦ by
          rcases h01 i hi ω with h0 | h1 <;> linarith
        linarith
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le

/-- **Panconesi--Srinivasan (1997) Theorem 3.2**: simultaneous upper-tail (`δ ^ 2 / (2 + δ)` and
`δ ^ 2 / 3`) and lower-tail (`δ ^ 2 / 2`) multiplicative Chernoff bounds for negatively
correlated `{0, 1}` random variables `(X i)_{i ∈ s}` at relative deviation `δ ∈ (0, 1)`. -/
theorem IsNegativelyCorrelatedBool.panconesi_srinivasan_chernoff
    (hnc : IsNegativelyCorrelatedBool P X)
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / (2 + δ)) ∧
    P.real {ω | (1 + δ) * (∑ i ∈ s, P[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 3) ∧
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, P[X i])} ≤
      Real.exp (-(∑ i ∈ s, P[X i]) * δ ^ 2 / 2) := by
  refine ⟨hnc.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ0.le, ?_,
    hnc.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ0.le⟩
  refine (hnc.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ0.le).trans ?_
  set μ : ℝ := ∑ i ∈ s, P[X i]
  have hμ : 0 ≤ μ := sum_integral_nonneg_of_zero_one hX h01
  have hdiv : μ * δ ^ 2 / 3 ≤ μ * δ ^ 2 / (2 + δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * δ ^ 2 / (2 + δ)) = -μ * δ ^ 2 / (2 + δ) := by ring
  have h2 : -(μ * δ ^ 2 / 3) = -μ * δ ^ 2 / 3 := by ring
  linarith

end ChernoffBounds

/-! ### Uniform fixed-size subset indicators -/

section UniformSubsetIndicators

private lemma uniformOn_finset_real_setOf {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (uniformOn (s : Set β)).real {x | p x} = ((s.filter p).card : ℝ) / (s.card : ℝ) := by
  classical
  have hinter : (uniformOn (s : Set β)).real {x | p x} =
      (uniformOn (s : Set β)).real ((s.filter p : Finset β) : Set β) := by
    rw [measureReal_def, measureReal_def, ← uniformOn_inter_self s.finite_toSet]
    congr 2; ext x; simp
  rw [hinter, measureReal_def, uniformOn_apply_finset]
  simp [ENNReal.toReal_div]

private lemma add_one_mul_choose_eq (m r : ℕ) :
    (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      have h0 : (1 : ℕ).choose (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hch1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := by
        simpa using Nat.choose_succ_succ m r
      have hch2 : (m + 1 + 1).choose (r + 1 + 1) =
          (m + 1).choose (r + 1) + (m + 1).choose (r + 1 + 1) := by
        simpa using Nat.choose_succ_succ (m + 1) (r + 1)
      calc
        (m + 1 + 1) * (m + 1).choose (r + 1)
          = (m + 1) * (m + 1).choose (r + 1) + (m + 1).choose (r + 1) := by ring
        _ = (m + 1) * (m.choose r + m.choose (r + 1)) + (m + 1).choose (r + 1) := by rw [hch1]
        _ = (m + 1) * m.choose r + (m + 1) * m.choose (r + 1) + (m + 1).choose (r + 1) := by ring
        _ = (r + 1) * (m + 1).choose (r + 1) +
              (r + 1 + 1) * (m + 1).choose (r + 1 + 1) + (m + 1).choose (r + 1) := by
            rw [ih r, ih (r + 1)]
        _ = (r + 1 + 1) * ((m + 1).choose (r + 1) + (m + 1).choose (r + 1 + 1)) := by ring
        _ = (r + 1 + 1) * (m + 1 + 1).choose (r + 1 + 1) := by rw [hch2]

private lemma choose_sub_one_div_choose_eq {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) :
    (((n - 1).choose (q - 1) : ℝ) / (n.choose q : ℝ)) = (q : ℝ) / (n : ℝ) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hq.trans hqn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hrm : r ≤ m := Nat.le_of_succ_le_succ hqn
  have hnat : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) :=
    add_one_mul_choose_eq m r
  have hreal : ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) =
      ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc_ne : (((m + 1).choose (r + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.succ_le_succ hrm)).ne'
  rw [div_eq_div_iff hc_ne hm_ne]
  linarith

private lemma choose_sub_div_choose_le_pow {n q k : ℕ} (hkq : k ≤ q) (hqn : q ≤ n) :
    (((n - k).choose (q - k) : ℝ) / (n.choose q : ℝ)) ≤ ((q : ℝ) / (n : ℝ)) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, pow_zero]
    have hc_pos : (0 : ℝ) < (n.choose q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hqn)
    rw [div_self hc_pos.ne']
  | succ k ih =>
    have hkq' : k ≤ q := Nat.le_of_succ_le hkq
    have h1qk : 1 ≤ q - k := by omega
    have hqknk : q - k ≤ n - k := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n - k)
    have hstep := choose_sub_one_div_choose_eq h1qk hqknk
    rw [Nat.sub_sub, Nat.sub_sub] at hstep
    have hfrac : (((q - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) ≤ (q : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hnk_pos hn_pos]
      have hqk_cast : ((q - k : ℕ) : ℝ) = (q : ℝ) - (k : ℝ) := Nat.cast_sub hkq'
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (hkq'.trans hqn)
      have hqn_cast : (q : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hqn
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [hqk_cast, hnk_cast]
      nlinarith
    have hc_nonneg : 0 ≤ (((n - k).choose (q - k) : ℝ) / (n.choose q : ℝ)) := by positivity
    have hprod_eq :
        (((n - (k + 1)).choose (q - (k + 1)) : ℝ) / (n.choose q : ℝ)) =
          (((n - (k + 1)).choose (q - (k + 1)) : ℝ) / ((n - k).choose (q - k) : ℝ)) *
            (((n - k).choose (q - k) : ℝ) / (n.choose q : ℝ)) := by
      have hc_ne : (((n - k).choose (q - k) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hqknk).ne'
      field_simp [hc_ne]
    rw [hprod_eq, hstep, pow_succ']
    exact mul_le_mul hfrac (ih hkq') hc_nonneg (by positivity)

private lemma card_filter_powersetCard_subset {α : Type*} [DecidableEq α]
    (U T : Finset α) {q : ℕ} (hTU : T ⊆ U) (hTq : #T ≤ q) :
    #((U.powersetCard q).filter fun C ↦ T ⊆ C) = (#U - #T).choose (q - #T) := by
  have heq :
      ((U.powersetCard q).filter fun C ↦ T ⊆ C) =
        (U.powersetCard q).filter fun C ↦ #(C ∩ T) = #T := by
    ext C
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    refine ⟨fun hTC ↦ by rw [Finset.inter_eq_right.mpr hTC], fun hcard ↦ ?_⟩
    exact Finset.inter_eq_right.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge)
  rw [heq, Finset.card_filter_powersetCard_card_inter U T hTq,
    Finset.inter_eq_right.mpr hTU, Nat.choose_self, one_mul, Finset.card_sdiff_of_subset hTU]

/-- **Negative correlation of uniform fixed-size subset indicators**: if `C` is drawn uniformly
at random from `U.powersetCard q` (`q ≤ #U`), the indicator family
`X i C := if i ∈ C then 1 else 0` (`i : α`) is negatively correlated. -/
theorem isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator
    {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] {U : Finset α} {q : ℕ} (hqU : q ≤ #U) :
    IsNegativelyCorrelatedBool (uniformOn (U.powersetCard q : Set (Finset α)))
      (fun (i : α) (C : Finset α) ↦ if i ∈ C then (1 : ℝ) else 0) := by
  classical
  intro S b
  set ΩU : Finset (Finset α) := U.powersetCard q
  have hΩU_card : #ΩU = (#U).choose q := Finset.card_powersetCard q U
  cases b
  · -- Case `b = false`: `X i C = 0 ↔ i ∉ C`
    have hset_lhs :
        {C : Finset α | ∀ i ∈ S, (if i ∈ C then (1 : ℝ) else 0) = if false then 1 else 0} =
          {C : Finset α | #(C ∩ S) = 0} := by
      ext C
      simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff,
        one_ne_zero, imp_false, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_inter]
      exact ⟨fun h i hi ↦ h i hi.2 hi.1, fun h i hiS hiC ↦ h i ⟨hiC, hiS⟩⟩
    rw [hset_lhs, uniformOn_finset_real_setOf, hΩU_card,
      Finset.card_filter_powersetCard_card_inter U S (Nat.zero_le q),
      Nat.choose_zero_right, one_mul, Nat.sub_zero]
    have hfactor : ∀ i ∈ S,
        (uniformOn (ΩU : Set (Finset α))).real
          {C : Finset α | (if i ∈ C then (1 : ℝ) else 0) = if false then 1 else 0} =
          if i ∈ U then ((#U - q : ℝ) / (#U : ℝ)) else 1 := by
      intro i _
      have heq_i :
          {C : Finset α | (if i ∈ C then (1 : ℝ) else 0) = if false then 1 else 0} =
            {C : Finset α | #(C ∩ {i}) = 0} := by
        ext C; by_cases hiC : i ∈ C <;> simp [hiC]
      rw [heq_i, uniformOn_finset_real_setOf, hΩU_card,
        Finset.card_filter_powersetCard_card_inter U {i} (Nat.zero_le q),
        Nat.choose_zero_right, one_mul, Nat.sub_zero]
      by_cases hiU : i ∈ U
      · have hU_pos : 0 < #U := Finset.card_pos.mpr ⟨i, hiU⟩
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hiU hnot),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hiU),
          Finset.card_singleton]
        by_cases hq0 : q = 0
        · subst hq0
          simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero]
          have hU_ne : (#U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU_pos.ne'
          rw [div_one, div_self hU_ne]
        · by_cases hq_eq : q = #U
          · subst hq_eq
            simp [Nat.choose_eq_zero_of_lt (by omega : #U - 1 < #U)]
          · have h1Uq : 1 ≤ #U - q := by omega
            have hq_le_sub : q ≤ #U - 1 := by omega
            have hsymm1 : (#U - 1).choose q = (#U - 1).choose (#U - 1 - q) :=
              (Nat.choose_symm hq_le_sub).symm
            have hsymm2 : (#U).choose q = (#U).choose (#U - q) := (Nat.choose_symm hqU).symm
            have hsub_eq : #U - 1 - q = #U - q - 1 := by omega
            rw [hsymm1, hsub_eq, hsymm2,
              choose_sub_one_div_choose_eq h1Uq (Nat.sub_le #U q), Nat.cast_sub hqU]
      · rw [ite_eq_right_iff.mpr (fun hin ↦ absurd hin hiU),
          Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hiU]
        have hc_pos : (0 : ℝ) < ((#U).choose q : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hqU)
        rw [div_self hc_pos.ne']
    rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    have hinter_eq : S.filter (fun i ↦ i ∈ U) = S ∩ U := by
      ext i; simp
    rw [hinter_eq]
    set k : ℕ := #(S ∩ U)
    have hkU : k ≤ #U := Finset.card_le_card Finset.inter_subset_right
    have hsdiff_card : #(U \ S) = #U - k := by
      have h1 : U \ S = U \ (S ∩ U) := by ext x; simp
      rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_right]
    rw [hsdiff_card]
    by_cases hq_le : q ≤ #U - k
    · have hsymm1 : (#U - k).choose q = (#U - k).choose (#U - q - k) := by
        have hsub : #U - k - q = #U - q - k := by omega
        rw [← hsub]
        exact (Nat.choose_symm hq_le).symm
      have hsymm2 : (#U).choose q = (#U).choose (#U - q) := (Nat.choose_symm hqU).symm
      rw [hsymm1, hsymm2, ← Nat.cast_sub hqU]
      exact choose_sub_div_choose_le_pow (by omega : k ≤ #U - q) (Nat.sub_le #U q)
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hq_le), Nat.cast_zero, zero_div]
      exact pow_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hqU)) (Nat.cast_nonneg _)) _
  · -- Case `b = true`: `X i C = 1 ↔ i ∈ C`
    have hset_lhs :
        {C : Finset α | ∀ i ∈ S, (if i ∈ C then (1 : ℝ) else 0) = if true then 1 else 0} =
          {C : Finset α | S ⊆ C} := by
      ext C; simp [Finset.subset_iff]
    rw [hset_lhs, uniformOn_finset_real_setOf, hΩU_card]
    by_cases hSU : S ⊆ U
    · have hfactor : ∀ i ∈ S,
          (uniformOn (ΩU : Set (Finset α))).real
            {C : Finset α | (if i ∈ C then (1 : ℝ) else 0) = if true then 1 else 0} =
            (q : ℝ) / (#U : ℝ) := by
        intro i hiS
        have hiU : i ∈ U := hSU hiS
        have heq_i :
            {C : Finset α | (if i ∈ C then (1 : ℝ) else 0) = if true then 1 else 0} =
              {C : Finset α | {i} ⊆ C} := by
          ext C; simp
        rw [heq_i, uniformOn_finset_real_setOf, hΩU_card]
        by_cases hq0 : q = 0
        · subst hq0
          have hemp : ((U.powersetCard 0).filter fun C ↦ ({i} : Finset α) ⊆ C) = ∅ := by
            ext C
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
              Finset.singleton_subset_iff, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨_, rfl⟩
            exact Finset.notMem_empty i
          rw [hemp, Finset.card_empty]; simp
        · have h1q : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
          rw [card_filter_powersetCard_subset U {i} (Finset.singleton_subset_iff.mpr hiU)
            (by simpa using h1q), Finset.card_singleton]
          exact choose_sub_one_div_choose_eq h1q hqU
      rw [Finset.prod_congr rfl hfactor, Finset.prod_const]
      by_cases hSq : #S ≤ q
      · rw [card_filter_powersetCard_subset U S hSU hSq]
        exact choose_sub_div_choose_le_pow hSq hqU
      · have hemp : ((U.powersetCard q).filter fun C ↦ S ⊆ C) = ∅ := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false,
            not_and]
          intro ⟨_, hCq⟩ hSC
          have := Finset.card_le_card hSC
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
    · have hemp : ((U.powersetCard q).filter fun C ↦ S ⊆ C) = ∅ := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false,
          not_and]
        intro ⟨hCU, _⟩ hSC
        exact hSU (hSC.trans hCU)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      refine Finset.prod_nonneg fun i _ ↦ ?_
      rw [uniformOn_finset_real_setOf]
      positivity

/-- **Marginal expectation of uniform fixed-size subset indicators**: for `i ∈ U` and `q ≤ #U`,
the expected value of `C ↦ if i ∈ C then 1 else 0` under `uniformOn (U.powersetCard q)` equals
`(q : ℝ) / (#U : ℝ)`. -/
theorem integral_uniformOn_powersetCard_indicator
    {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] {U : Finset α} {q : ℕ}
    (hqU : q ≤ #U) {i : α} (hiU : i ∈ U) :
    (uniformOn (U.powersetCard q : Set (Finset α)))[fun C ↦ if i ∈ C then (1 : ℝ) else 0] =
      (q : ℝ) / (#U : ℝ) := by
  classical
  have hne : (U.powersetCard q : Set (Finset α)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hqU
  have hprob : IsProbabilityMeasure (uniformOn (U.powersetCard q : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
  have hae : AEMeasurable (fun C : Finset α ↦ if i ∈ C then (1 : ℝ) else 0)
      (uniformOn (U.powersetCard q : Set (Finset α))) :=
    Set.aemeasurable_uniformOn _ _
  rw [integral_eq_measureReal_eq_one hae (fun C ↦ by by_cases hi : i ∈ C <;> simp [hi])]
  have heq :
      {C : Finset α | (if i ∈ C then (1 : ℝ) else 0) = 1} =
        {C : Finset α | {i} ⊆ C} := by
    ext C; by_cases hi : i ∈ C <;> simp [hi]
  rw [heq, uniformOn_finset_real_setOf, Finset.card_powersetCard]
  by_cases hq0 : q = 0
  · subst hq0
    have hemp : ((U.powersetCard 0).filter fun C ↦ ({i} : Finset α) ⊆ C) = ∅ := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.singleton_subset_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩
      exact Finset.notMem_empty i
    rw [hemp, Finset.card_empty]; simp
  · have h1q : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    rw [card_filter_powersetCard_subset U {i} (Finset.singleton_subset_iff.mpr hiU)
      (by simpa using h1q), Finset.card_singleton]
    exact choose_sub_one_div_choose_eq h1q hqU

/-- **Upper-tail Chernoff bound for uniform fixed-size subset intersections**: for `A ⊆ U`,
`q ≤ #U`, and `δ ≥ 0`, when `C` is drawn uniformly from `U.powersetCard q`,
`P.real {C | (1 + δ) * (q * #A / #U) ≤ #(C ∩ A)} ≤ exp (-(q * #A / #U) * δ ^ 2 / (2 + δ))`. -/
theorem uniformOn_powersetCard_card_inter_ge_one_add_mul_le_exp
    {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] {U A : Finset α} {q : ℕ} {δ : ℝ}
    (hAU : A ⊆ U) (hqU : q ≤ #U) (hδ : 0 ≤ δ) :
    (uniformOn (U.powersetCard q : Set (Finset α))).real
      {C | (1 + δ) * ((q : ℝ) * (#A : ℝ) / (#U : ℝ)) ≤ (#(C ∩ A) : ℝ)} ≤
        Real.exp (-((q : ℝ) * (#A : ℝ) / (#U : ℝ)) * δ ^ 2 / (2 + δ)) := by
  classical
  have hne : (U.powersetCard q : Set (Finset α)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hqU
  have hprob : IsProbabilityMeasure (uniformOn (U.powersetCard q : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
  let X : α → Finset α → ℝ := fun i C ↦ if i ∈ C then 1 else 0
  have hnc := isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator (α := α) hqU
  have hX : ∀ i ∈ A, AEMeasurable (X i) (uniformOn (U.powersetCard q : Set (Finset α))) :=
    fun i _ ↦ Set.aemeasurable_uniformOn _ _
  have h01 : ∀ i ∈ A, ∀ C, X i C = 0 ∨ X i C = 1 := fun i _ C ↦ by
    by_cases hi : i ∈ C <;> simp [X, hi]
  have hsum_X : ∀ C, ∑ i ∈ A, X i C = (#(C ∩ A) : ℝ) := fun C ↦ by
    have hinter : A.filter (fun i ↦ i ∈ C) = C ∩ A := by ext i; simp [and_comm]
    dsimp only [X]
    rw [Finset.sum_boole, hinter]
  have hsum_mean :
      ∑ i ∈ A, (uniformOn (U.powersetCard q : Set (Finset α)))[X i] =
        (q : ℝ) * (#A : ℝ) / (#U : ℝ) := by
    calc
      ∑ i ∈ A, (uniformOn (U.powersetCard q : Set (Finset α)))[X i]
        = ∑ _i ∈ A, ((q : ℝ) / (#U : ℝ)) :=
          Finset.sum_congr rfl fun i hiA ↦ integral_uniformOn_powersetCard_indicator hqU (hAU hiA)
      _ = (#A : ℝ) * ((q : ℝ) / (#U : ℝ)) := by simp
      _ = (q : ℝ) * (#A : ℝ) / (#U : ℝ) := by ring
  have h := hnc.measureReal_sum_ge_one_add_mul_le_exp (s := A) hX h01 hδ
  dsimp only [X] at hsum_X hsum_mean
  simpa only [hsum_X, hsum_mean] using h

/-- **Lower-tail Chernoff bound for uniform fixed-size subset intersections**: for `A ⊆ U`,
`q ≤ #U`, and `δ ≥ 0`, when `C` is drawn uniformly from `U.powersetCard q`,
`P.real {C | #(C ∩ A) ≤ (1 - δ) * (q * #A / #U)} ≤ exp (-(q * #A / #U) * δ ^ 2 / 2)`. -/
theorem uniformOn_powersetCard_card_inter_le_one_sub_mul_le_exp
    {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] {U A : Finset α} {q : ℕ} {δ : ℝ}
    (hAU : A ⊆ U) (hqU : q ≤ #U) (hδ : 0 ≤ δ) :
    (uniformOn (U.powersetCard q : Set (Finset α))).real
      {C | (#(C ∩ A) : ℝ) ≤ (1 - δ) * ((q : ℝ) * (#A : ℝ) / (#U : ℝ))} ≤
        Real.exp (-((q : ℝ) * (#A : ℝ) / (#U : ℝ)) * δ ^ 2 / 2) := by
  classical
  have hne : (U.powersetCard q : Set (Finset α)).Nonempty :=
    Finset.powersetCard_nonempty.mpr hqU
  have hprob : IsProbabilityMeasure (uniformOn (U.powersetCard q : Set (Finset α))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
  let X : α → Finset α → ℝ := fun i C ↦ if i ∈ C then 1 else 0
  have hnc := isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator (α := α) hqU
  have hX : ∀ i ∈ A, AEMeasurable (X i) (uniformOn (U.powersetCard q : Set (Finset α))) :=
    fun i _ ↦ Set.aemeasurable_uniformOn _ _
  have h01 : ∀ i ∈ A, ∀ C, X i C = 0 ∨ X i C = 1 := fun i _ C ↦ by
    by_cases hi : i ∈ C <;> simp [X, hi]
  have hsum_X : ∀ C, ∑ i ∈ A, X i C = (#(C ∩ A) : ℝ) := fun C ↦ by
    have hinter : A.filter (fun i ↦ i ∈ C) = C ∩ A := by ext i; simp [and_comm]
    dsimp only [X]
    rw [Finset.sum_boole, hinter]
  have hsum_mean :
      ∑ i ∈ A, (uniformOn (U.powersetCard q : Set (Finset α)))[X i] =
        (q : ℝ) * (#A : ℝ) / (#U : ℝ) := by
    calc
      ∑ i ∈ A, (uniformOn (U.powersetCard q : Set (Finset α)))[X i]
        = ∑ _i ∈ A, ((q : ℝ) / (#U : ℝ)) :=
          Finset.sum_congr rfl fun i hiA ↦ integral_uniformOn_powersetCard_indicator hqU (hAU hiA)
      _ = (#A : ℝ) * ((q : ℝ) / (#U : ℝ)) := by simp
      _ = (q : ℝ) * (#A : ℝ) / (#U : ℝ) := by ring
  have h := hnc.measureReal_sum_le_one_sub_mul_le_exp (s := A) hX h01 hδ
  dsimp only [X] at hsum_X hsum_mean
  simpa only [hsum_X, hsum_mean] using h

end UniformSubsetIndicators

/-! ### Non-vacuity and strict negative-correlation witness -/

section Witness

/-- **Non-vacuity and strict negative-correlation witness**: under uniform sampling of a
`1`-element subset `C` from `Fin 2`, the coordinate indicators `0 ∈ C` and `1 ∈ C` are
negatively correlated with marginal probabilities `1 / 2`, joint probability
`P.real {C | 0 ∈ C ∧ 1 ∈ C} = 0 < (1 / 2) * (1 / 2)`, and a strictly positive upper-tail
probability `1 / 2 < exp (-1 / 6)` at `A = {0}` and `δ = 1`. -/
theorem exists_nontrivial_negativelyCorrelatedBool_witness :
    let P := uniformOn (((Finset.univ : Finset (Fin 2)).powersetCard 1 : Set (Finset (Fin 2))))
    Nontrivial (Finset (Fin 2)) ∧
    IsProbabilityMeasure P ∧
    IsNegativelyCorrelatedBool P (fun (i : Fin 2) (C : Finset (Fin 2)) ↦ if i ∈ C then 1 else 0) ∧
    P.real {C | (0 : Fin 2) ∈ C} = 1 / 2 ∧
    P.real {C | (1 : Fin 2) ∈ C} = 1 / 2 ∧
    P.real {C | (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C} = 0 ∧
    P.real {C | (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C} <
      P.real {C | (0 : Fin 2) ∈ C} * P.real {C | (1 : Fin 2) ∈ C} ∧
    0 < P.real {C | (1 + 1) * ((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) /
      (#(Finset.univ : Finset (Fin 2)) : ℝ)) ≤ (#(C ∩ {0}) : ℝ)} ∧
    P.real {C | (1 + 1) * ((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) /
      (#(Finset.univ : Finset (Fin 2)) : ℝ)) ≤ (#(C ∩ {0}) : ℝ)} <
      Real.exp (-((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) /
        (#(Finset.univ : Finset (Fin 2)) : ℝ)) * 1 ^ 2 / (2 + 1)) := by
  dsimp only
  set U : Finset (Fin 2) := Finset.univ
  have hU_card : #U = 2 := Finset.card_fin 2
  have hU_real : (#U : ℝ) = 2 := by exact_mod_cast hU_card
  have hqU : 1 ≤ #U := by omega
  have hne : (U.powersetCard 1 : Set (Finset (Fin 2))).Nonempty :=
    Finset.powersetCard_nonempty.mpr hqU
  have hprob : IsProbabilityMeasure (uniformOn (U.powersetCard 1 : Set (Finset (Fin 2)))) :=
    isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
  have h0 : (uniformOn (U.powersetCard 1 : Set (Finset (Fin 2)))).real {C | (0 : Fin 2) ∈ C} =
      1 / 2 := by
    rw [uniformOn_finset_real_setOf]
    have hc1 : #((U.powersetCard 1).filter fun C : Finset (Fin 2) ↦ (0 : Fin 2) ∈ C) = 1 := by
      decide
    have hc2 : #(U.powersetCard 1) = 2 := by decide
    rw [hc1, hc2]; norm_num
  have h1 : (uniformOn (U.powersetCard 1 : Set (Finset (Fin 2)))).real {C | (1 : Fin 2) ∈ C} =
      1 / 2 := by
    rw [uniformOn_finset_real_setOf]
    have hc1 : #((U.powersetCard 1).filter fun C : Finset (Fin 2) ↦ (1 : Fin 2) ∈ C) = 1 := by
      decide
    have hc2 : #(U.powersetCard 1) = 2 := by decide
    rw [hc1, hc2]; norm_num
  have h01 : (uniformOn (U.powersetCard 1 : Set (Finset (Fin 2)))).real
      {C | (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C} = 0 := by
    rw [uniformOn_finset_real_setOf]
    have hc0 : #((U.powersetCard 1).filter fun C : Finset (Fin 2) ↦
        (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C) = 0 := by
      decide
    rw [hc0]; simp
  have htail_val : (uniformOn (U.powersetCard 1 : Set (Finset (Fin 2)))).real
      {C | (1 + 1) * ((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) / (#U : ℝ)) ≤
        (#(C ∩ {0}) : ℝ)} = 1 / 2 := by
    have hset :
        {C : Finset (Fin 2) |
          (1 + 1) * ((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) / (#U : ℝ)) ≤ (#(C ∩ {0}) : ℝ)} =
          {C : Finset (Fin 2) | (0 : Fin 2) ∈ C} := by
      ext C
      simp only [Finset.card_singleton, Nat.cast_one, hU_real, Set.mem_ofPred_eq]
      by_cases hC0 : (0 : Fin 2) ∈ C
      · have hinter : C ∩ {0} = {0} :=
          Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hC0)
        rw [hinter]
        simp only [Finset.card_singleton, Nat.cast_one, hC0, iff_true]
        norm_num
      · have hinter : C ∩ {0} = ∅ := Finset.inter_singleton_of_notMem hC0
        rw [hinter]
        simp only [Finset.card_empty, Nat.cast_zero, hC0, iff_false, not_le]
        norm_num
    rw [hset, h0]
  have htail_lt : (1 / 2 : ℝ) <
      Real.exp (-((1 : ℝ) * (#({0} : Finset (Fin 2)) : ℝ) / (#U : ℝ)) * 1 ^ 2 / (2 + 1)) := by
    simp only [Finset.card_singleton, Nat.cast_one, hU_real]
    linarith [Real.add_one_le_exp (-((1 : ℝ) * 1 / 2) * 1 ^ 2 / (2 + 1))]
  refine ⟨inferInstance, hprob,
    isNegativelyCorrelatedBool_uniformOn_powersetCard_indicator hqU, h0, h1, h01, ?_, ?_, ?_⟩
  · rw [h01, h0, h1]; norm_num
  · rw [htail_val]; norm_num
  · rwa [htail_val]

end Witness

end ProbabilityTheory
