module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import TauCeti.Probability.DeFinetti.Mixture
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Exchangeability.ConditionallyIID.CoinFlips
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Basic
public import TauCeti.Probability.Process.PathLaw.Mixture

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.DeFinetti.CanonicalMixture
import TauCeti.Probability.DeFinetti.EmpiricalMeasure

/-!
# Binary de Finetti Theory, Hausdorff Moment Correspondence, and Pólya Urn Predictive Calculus

Bruno de Finetti's 1931 binary representation theorem, its Hausdorff moment correspondence on
`[0, 1]` (`unitInterval`), and Pólya's Beta--Bernoulli contagion urn path law:

1. Binary word statistics (`PaperLib.ProbabilityTheory.trueCount`,
   `PaperLib.ProbabilityTheory.canonicalSplitWord`), success-run moments
   `PaperLib.ProbabilityTheory.binarySuccessMoment`, the Giry readout
   `PaperLib.ProbabilityTheory.evalTrueUnit`, and Pólya's urn law
   `PaperLib.ProbabilityTheory.polyaUrnMeasure`.
2. Word-count invariance and binomial level-set masses under `TauCeti.Probability.ExchangeableAt`,
   iterated forward-difference identities, complete monotonicity of `binarySuccessMoment`, and the
   non-exchangeable deterministic witness `PaperLib.ProbabilityTheory.impulseBoolPath`.
3. The Giry Bernoulli isomorphism `PaperLib.ProbabilityTheory.coinKernelMeasurableEquiv`, the
   equivalence between binary exchangeability and `[0, 1]` integral representation, uniqueness of
   the regular representing measure (`TauCeti.hausdorffMeasure`), and agreement with
   `TauCeti.Probability.deFinettiMeasure`.
4. Pólya urn Euler Beta and rising-factorial cylinder formulas, pushforward identification with
   `TauCeti.Probability.betaBinomialMeasure`, Pólya's predictive rule and Laplace's rule of
   succession, positive coordinate covariance, non-independence, and almost-sure Beta limit law.

## Main declarations

* `PaperLib.ProbabilityTheory.trueCount`, `PaperLib.ProbabilityTheory.canonicalSplitWord`,
  `PaperLib.ProbabilityTheory.binarySuccessMoment`, `PaperLib.ProbabilityTheory.evalTrueUnit`,
  `PaperLib.ProbabilityTheory.polyaUrnMeasure`
* `PaperLib.ProbabilityTheory.ExchangeableAt.prefixLaw_singleton_eq_of_trueCount_eq`,
  `PaperLib.ProbabilityTheory.ExchangeableAt.prefixLaw_real_setOf_trueCount_eq`,
  `PaperLib.ProbabilityTheory.neg_one_pow_mul_fwdDiff_iter_binarySuccessMoment`,
  `PaperLib.ProbabilityTheory.isCompletelyMonotoneSeq_binarySuccessMoment`,
  `PaperLib.ProbabilityTheory.impulseBoolPath`
* `PaperLib.ProbabilityTheory.coinKernelMeasurableEquiv`,
  `PaperLib.ProbabilityTheory.exchangeable_bool_iff_exists_finiteMeasure_unitInterval`,
  `PaperLib.ProbabilityTheory.existsUnique_regular_unitInterval_of_exchangeable`,
  `PaperLib.ProbabilityTheory.map_evalTrueUnit_deFinettiMeasure_eq_hausdorffMeasure`
* `PaperLib.ProbabilityTheory.polyaUrnMeasure_real_cylinder_eq_beta_div`,
  `PaperLib.ProbabilityTheory.polyaUrnMeasure_real_cylinder_eq_prod_div`,
  `PaperLib.ProbabilityTheory.map_trueCount_polyaUrnMeasure`,
  `PaperLib.ProbabilityTheory.polyaUrnMeasure_predictive_true`,
  `PaperLib.ProbabilityTheory.laplace_rule_of_succession`,
  `PaperLib.ProbabilityTheory.boolIndicator`,
  `PaperLib.ProbabilityTheory.covariance_boolIndicator_polyaUrnMeasure`,
  `PaperLib.ProbabilityTheory.not_iIndepFun_polyaUrnMeasure`,
  `PaperLib.ProbabilityTheory.exists_hasLaw_betaMeasure_tendsto_polyaUrnMeasure`

## References

* Stanislav Volkov, Magnus Wiktorsson, *First to reach $n$ game*, arXiv:2506.08782 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory fwdDiff

/-! ### 1. Binary word counts, success-run moments, and Pólya urn path laws -/

namespace PaperLib.ProbabilityTheory

/-- Empirical success count `|{i : Fin n | w i = true}|` of a finite Boolean word `w`. -/
@[expose] def trueCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = true).card

/-- Definitional expansion of `trueCount w` as the cardinality of `{i : Fin n | w i = true}`. -/
theorem trueCount_def {n : ℕ} (w : Fin n → Bool) :
    trueCount w = (Finset.univ.filter fun i ↦ w i = true).card := rfl

/-- The empty Boolean word has success count `0`. -/
@[simp, grind =] theorem trueCount_zero (w : Fin 0 → Bool) : trueCount w = 0 := by simp [trueCount]

/-- The constant-`true` word of length `n` has success count `n`. -/
@[simp, grind =] theorem trueCount_const_true (n : ℕ) : trueCount (fun _ : Fin n ↦ true) = n := by
  simp [trueCount]

/-- The constant-`false` word of length `n` has success count `0`. -/
@[simp, grind =] theorem trueCount_const_false (n : ℕ) : trueCount (fun _ : Fin n ↦ false) = 0 := by
  simp [trueCount]

/-- The success count of a length-`n` Boolean word never exceeds `n`. -/
theorem trueCount_le {n : ℕ} (w : Fin n → Bool) : trueCount w ≤ n := by
  simpa [trueCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i ↦ w i = true

/-- The failure count `|{i : Fin n | w i = false}|` of `w` equals `n - trueCount w`. -/
theorem card_filter_false_eq_sub_trueCount {n : ℕ} (w : Fin n → Bool) :
    (Finset.univ.filter fun i ↦ w i = false).card = n - trueCount w := by
  have hpart : (Finset.univ.filter fun i : Fin n ↦ w i = false).card +
      (Finset.univ.filter fun i : Fin n ↦ w i = true).card = n := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, (if w i = false then 1 else 0) + (if w i = true then 1 else 0) = 1 :=
      fun i ↦ by cases w i <;> rfl
    simp [h1]
  rw [trueCount_def]; omega

/-- Reindexing a Boolean word along an equivalence of `Fin` indices preserves `trueCount`. -/
theorem trueCount_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin n → Bool) :
    trueCount (w ∘ e) = trueCount w := by
  rw [trueCount_def, trueCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ hij ↦ e.injective hij) fun j hj ↦
      ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

private lemma trueCount_comp_finCast {m n : ℕ} (h : m = n) (w : Fin n → Bool) :
    trueCount (w ∘ Fin.cast h) = trueCount w := by subst h; rfl

/-- Appending one Boolean symbol `b` to `w` increments `trueCount` by `1` if `b = true` and `0`
otherwise. -/
@[simp, grind =] theorem trueCount_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    trueCount (Fin.snoc w b) = trueCount w + if b then 1 else 0 := by
  rw [trueCount_def, trueCount_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

/-- The canonical split Boolean word of length `k + r` taking value `true` on `{0, …, k - 1}` and
`false` on `{k, …, k + r - 1}`. -/
@[expose] def canonicalSplitWord (k r : ℕ) : Fin (k + r) → Bool := fun i ↦ decide (i.val < k)

/-- Definitional expansion of `canonicalSplitWord k r`. -/
theorem canonicalSplitWord_def (k r : ℕ) :
    canonicalSplitWord k r = fun i ↦ decide (i.val < k) := rfl

/-- Coordinatewise evaluation of `canonicalSplitWord k r` at index `i : Fin (k + r)`. -/
@[simp, grind =] theorem canonicalSplitWord_apply (k r : ℕ) (i : Fin (k + r)) :
    canonicalSplitWord k r i = decide (i.val < k) := rfl

/-- The canonical split word `canonicalSplitWord k r` has `trueCount` equal to `k`. -/
@[simp, grind =]
theorem trueCount_canonicalSplitWord (k r : ℕ) : trueCount (canonicalSplitWord k r) = k := by
  rw [trueCount_def]
  have hbij : (Finset.univ.filter fun i : Fin (k + r) ↦ canonicalSplitWord k r i = true).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, canonicalSplitWord_apply,
        decide_eq_true_eq, true_and] at hi; exact Finset.mem_range.mpr hi
    · have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, Nat.lt_of_lt_of_le hmk (Nat.le_add_right k r)⟩, by simp [hmk], rfl⟩
  simpa using hbij

/-- With `r = 0`, `canonicalSplitWord k 0` is the all-`true` word of length `k`. -/
theorem canonicalSplitWord_zero_right (k : ℕ) :
    canonicalSplitWord k 0 = fun _ : Fin k ↦ true := by ext i; simp [canonicalSplitWord_apply]

/-- Appending `false` to `canonicalSplitWord k r` yields `canonicalSplitWord k (r + 1)`. -/
theorem snoc_canonicalSplitWord_false (k r : ℕ) :
    Fin.snoc (canonicalSplitWord k r) false = canonicalSplitWord k (r + 1) := by
  ext i; refine Fin.lastCases (by simp [canonicalSplitWord_apply]) (fun j ↦ ?_) i
  simp [canonicalSplitWord_apply, Fin.val_castSucc]

/-- Binary success-run moment sequence `m_k = (P_{X, k})_ℝ({(true, …, true)})` of a `Bool`-valued
process `X : ℕ → Ω → Bool` under a measure `μ`. -/
@[expose] noncomputable def binarySuccessMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Bool) (k : ℕ) : ℝ :=
  (TauCeti.Probability.prefixLaw μ X k {fun _ ↦ true}).toReal

/-- Definitional expansion of `binarySuccessMoment μ X k` via `ENNReal.toReal`. -/
theorem binarySuccessMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Bool) (k : ℕ) :
    binarySuccessMoment μ X k = (TauCeti.Probability.prefixLaw μ X k {fun _ ↦ true}).toReal := rfl

/-- Expression of `binarySuccessMoment μ X k` using the real-valued measure `.real`. -/
theorem binarySuccessMoment_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Bool) (k : ℕ) :
    binarySuccessMoment μ X k = (TauCeti.Probability.prefixLaw μ X k).real {fun _ ↦ true} := rfl

/-- Every term of `binarySuccessMoment μ X` is nonnegative. -/
theorem binarySuccessMoment_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Bool) (k : ℕ) : 0 ≤ binarySuccessMoment μ X k :=
  ENNReal.toReal_nonneg

/-- At `k = 0`, `binarySuccessMoment μ X 0` equals the total real mass `μ.real Set.univ`. -/
@[simp, grind =] theorem binarySuccessMoment_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Bool) : binarySuccessMoment μ X 0 = μ.real Set.univ := by
  have hmeas : Measurable fun ω : Ω ↦ fun i : Fin 0 ↦ X i.val ω :=
    Measurable.of_eval fun i ↦ i.elim0
  have hpre : (fun ω : Ω ↦ fun i : Fin 0 ↦ X i.val ω) ⁻¹' {fun _ : Fin 0 ↦ true} = Set.univ := by
    ext ω; simp [Subsingleton.elim (fun i : Fin 0 ↦ X i.val ω) (fun _ ↦ true)]
  rw [binarySuccessMoment_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.map_apply hmeas (measurableSet_singleton _), hpre, measureReal_def]

/-- Evaluation readout sending a Borel probability measure `Q` on `Bool` to `Q({true}) ∈ [0, 1]`. -/
@[expose] noncomputable def evalTrueUnit (Q : ProbabilityMeasure Bool) : unitInterval :=
  ⟨((Q : Measure Bool) {true}).toReal, ENNReal.toReal_nonneg, measureReal_le_one⟩

/-- Definitional expansion of `evalTrueUnit Q` as a subtype element of `unitInterval`. -/
theorem evalTrueUnit_def (Q : ProbabilityMeasure Bool) : evalTrueUnit Q =
    ⟨((Q : Measure Bool) {true}).toReal, ENNReal.toReal_nonneg, measureReal_le_one⟩ := rfl

/-- Real coercion of `evalTrueUnit Q` as the real mass of `{true}` under `Q`. -/
@[simp, grind =] theorem coe_evalTrueUnit (Q : ProbabilityMeasure Bool) :
    (evalTrueUnit Q : ℝ) = ((Q : Measure Bool) {true}).toReal := rfl

/-- `evalTrueUnit` is measurable with respect to the Giry σ-algebra on `ProbabilityMeasure Bool`. -/
@[fun_prop] theorem measurable_evalTrueUnit : Measurable evalTrueUnit :=
  (ENNReal.measurable_toReal.comp ((Measure.measurable_coe (measurableSet_singleton true)).comp
    measurable_subtypeVal)).subtype_mk

/-- Complementary mass formula `1 - evalTrueUnit Q = Q_ℝ({false})` on `ProbabilityMeasure Bool`. -/
theorem one_sub_coe_evalTrueUnit (Q : ProbabilityMeasure Bool) :
    1 - (evalTrueUnit Q : ℝ) = ((Q : Measure Bool) {false}).toReal := by
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  have hsum : (Q : Measure Bool).real Set.univ =
      (Q : Measure Bool).real {true} + (Q : Measure Bool).real {false} := by
    rw [huniv, measureReal_union (by simp) (measurableSet_singleton false)]
  rw [probReal_univ] at hsum; rw [coe_evalTrueUnit, ← measureReal_def, ← measureReal_def]; linarith

private lemma measurable_coinKernel_infinitePi :
    Measurable fun p : unitInterval ↦
      Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool) :=
  TauCeti.MeasureTheory.measurable_infinitePi_const.comp TauCeti.Probability.measurable_coinKernel

private lemma measurableSet_cylinder_bool {n : ℕ} (w : Fin n → Bool) :
    MeasurableSet {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} := by
  have heq : {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} =
      (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) ⁻¹' {w} := by ext x; simp [funext_iff]
  rw [heq]; exact (Measurable.of_eval fun i ↦ measurable_pi_apply i.val) (measurableSet_singleton w)

/-- Pólya's contagion urn path law `Π_{a, b}` on `ℕ → Bool`: for `0 < a` and `0 < b`, the
infinite-product Bernoulli mixture directed by `betaMeasure a b` pushed onto `unitInterval`, and
`0` outside the positive parameter quadrant. -/
@[expose] noncomputable def polyaUrnMeasure (a b : ℝ) : Measure (ℕ → Bool) :=
  if 0 < a ∧ 0 < b then
    ((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).bind
      (fun p ↦ Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool))
  else 0

/-- Definitional expansion of `polyaUrnMeasure a b`. -/
theorem polyaUrnMeasure_def (a b : ℝ) : polyaUrnMeasure a b =
    if 0 < a ∧ 0 < b then
      ((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).bind
        (fun p ↦ Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool))
    else 0 := rfl

/-- Mixture presentation of `polyaUrnMeasure a b` for `0 < a` and `0 < b`. -/
theorem polyaUrnMeasure_eq_bind {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polyaUrnMeasure a b =
      ((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).bind
        (fun p ↦
          Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)) :=
  ite_eq_left ⟨ha, hb⟩

/-- Outside `0 < a ∧ 0 < b`, `polyaUrnMeasure a b` is the zero measure. -/
@[simp, grind =] theorem polyaUrnMeasure_eq_zero_of_invalid {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    polyaUrnMeasure a b = 0 := ite_eq_right h

/-- Presentation of `polyaUrnMeasure a b` (`0 < a`, `0 < b`) as a `Measure.deFinettiBarycenter`. -/
theorem polyaUrnMeasure_eq_deFinettiBarycenter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polyaUrnMeasure a b = Measure.deFinettiBarycenter
      (((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).map
        TauCeti.Probability.coinKernel) := by
  rw [polyaUrnMeasure_eq_bind ha hb, Measure.deFinettiBarycenter_def,
    Measure.bind_map TauCeti.Probability.measurable_coinKernel.aemeasurable
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable]

/-- For `0 < a` and `0 < b`, `polyaUrnMeasure a b` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_polyaUrnMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (polyaUrnMeasure a b) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  rw [polyaUrnMeasure_eq_deFinettiBarycenter ha hb]; infer_instance

/-- For all real parameters `a, b`, `polyaUrnMeasure a b` is an exchangeable path law on
`ℕ → Bool`. -/
theorem exchangeableLaw_polyaUrnMeasure (a b : ℝ) :
    TauCeti.Probability.ExchangeableLaw (polyaUrnMeasure a b) := by
  by_cases hab : 0 < a ∧ 0 < b
  · have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
      ProbabilityTheory.isProbabilityMeasureBeta hab.1 hab.2
    rw [polyaUrnMeasure_eq_deFinettiBarycenter hab.1 hab.2]
    exact TauCeti.Probability.exchangeableLaw_deFinettiBarycenter
  · rw [polyaUrnMeasure_eq_zero_of_invalid hab]
    exact TauCeti.Probability.ExchangeableLaw.intro fun _ ↦ Measure.map_zero _

/-- The coordinate projections on `ℕ → Bool` form an exchangeable sequence under
`polyaUrnMeasure a b` for all `a, b : ℝ`. -/
theorem exchangeable_polyaUrnMeasure (a b : ℝ) :
    TauCeti.Probability.Exchangeable (polyaUrnMeasure a b) (fun m x ↦ x m) := by
  refine TauCeti.Probability.exchangeable_of_exchangeableLaw_pathLaw
    (fun m ↦ (measurable_pi_apply m).aemeasurable) ?_
  rw [TauCeti.Probability.pathLaw_coord]; exact exchangeableLaw_polyaUrnMeasure a b

/-! ### 2. Sufficiency of success counts and forward-difference combinatorics -/

/-- Any two Boolean words `w, w' : Fin n → Bool` with equal `trueCount` differ by a permutation
of `Fin n`. -/
theorem exists_perm_comp_eq_of_trueCount_eq {n : ℕ} {w w' : Fin n → Bool}
    (hw : trueCount w = trueCount w') : ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w' := by
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ w i = true
  let A' : Finset (Fin n) := Finset.univ.filter fun i ↦ w' i = true
  have hcardA : A'.card = A.card := by simpa [A, A', trueCount_def] using hw.symm
  have hcardAc : A'ᶜ.card = Aᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hcardA]
  let e₁ : {i : Fin n // i ∈ A'} ≃ {i : Fin n // i ∈ A} := Finset.equivOfCardEq hcardA
  let e₂ : {i : Fin n // i ∉ A'} ≃ {i : Fin n // i ∉ A} :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm).trans <|
      (Finset.equivOfCardEq hcardAc).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A')).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ A)))
  refine ⟨σ, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ A'
  · have hσi : σ i ∈ A := by
      have hdef : σ i = (e₁ ⟨i, hi⟩).val := by simp [σ, hi]
      rw [hdef]; exact (e₁ ⟨i, hi⟩).property
    rw [Function.comp_apply, (Finset.mem_filter.mp hσi).2, (Finset.mem_filter.mp hi).2]
  · have hσi : σ i ∉ A := by
      have hdef : σ i = (e₂ ⟨i, hi⟩).val := by simp [σ, hi]
      rw [hdef]; exact (e₂ ⟨i, hi⟩).property
    have hw1 : w (σ i) = false := by
      cases hval : w (σ i)
      · rfl
      · exact False.elim (hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩))
    have hw2 : w' i = false := by
      cases hval : w' i
      · rfl
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩))
    rw [Function.comp_apply, hw1, hw2]

/-- The number of Boolean words `w : Fin n → Bool` with `trueCount w = k` is `n.choose k`. -/
theorem card_filter_trueCount_eq (n k : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool ↦ trueCount w = k).card = n.choose k := by
  have hbij : (Finset.univ.filter fun w : Fin n → Bool ↦ trueCount w = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun i ↦ w i = true) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simpa [trueCount_def] using (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ h; ext i; rw [Bool.eq_iff_iff]
      simpa using congrArg (fun s : Finset (Fin n) ↦ i ∈ s) h
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp⟩
      have hsub : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ s) = true) = s := by ext i; simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [trueCount_def, hsub, hs.2]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

section WordCountInvariance

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool} {n : ℕ}

/-- Word-count invariance: under `n`-exchangeability and a.e.-measurable prefix coordinates, the
`n`-prefix singleton mass of a Boolean word depends only on its `trueCount`. -/
theorem ExchangeableAt.prefixLaw_singleton_eq_of_trueCount_eq
    (h : ExchangeableAt μ X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ)
    {w w' : Fin n → Bool} (hw : trueCount w = trueCount w') :
    prefixLaw μ X n {w} = prefixLaw μ X n {w'} := by
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_trueCount_eq hw
  exact (h.prefixLaw_singleton_comp hX w σ).symm

/-- Real-mass version of `ExchangeableAt.prefixLaw_singleton_eq_of_trueCount_eq`. -/
theorem ExchangeableAt.prefixLaw_real_singleton_eq_of_trueCount_eq
    (h : ExchangeableAt μ X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ)
    {w w' : Fin n → Bool} (hw : trueCount w = trueCount w') :
    (prefixLaw μ X n).real {w} = (prefixLaw μ X n).real {w'} := by
  simp only [measureReal_def, ExchangeableAt.prefixLaw_singleton_eq_of_trueCount_eq h hX hw]

/-- Binomial level-set formula under `n`-exchangeability: for `k ≤ n`, the real `n`-prefix mass of
all words with `trueCount w = k` equals `n.choose k` times the mass of the canonical split word. -/
theorem ExchangeableAt.prefixLaw_real_setOf_trueCount_eq [IsFiniteMeasure μ] {k : ℕ}
    (h : ExchangeableAt μ X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) (hk : k ≤ n) :
    (prefixLaw μ X n).real {w | trueCount w = k} =
      (n.choose k : ℝ) *
        (prefixLaw μ X n).real
          {canonicalSplitWord k (n - k) ∘ Fin.cast (Nat.add_sub_of_le hk).symm} := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter fun w : Fin n → Bool ↦ trueCount w = k
  let w₀ : Fin n → Bool :=
    canonicalSplitWord k (n - k) ∘ Fin.cast (Nat.add_sub_of_le hk).symm
  have hw₀ : trueCount w₀ = k := by
    rw [trueCount_comp_finCast, trueCount_canonicalSplitWord]
  have hset :
      {w : Fin n → Bool | trueCount w = k} = (S : Set (Fin n → Bool)) := by
    ext w; simp [S]
  rw [hset, ← sum_measureReal_singleton]
  have hconst : ∀ w ∈ S, (prefixLaw μ X n).real {w} = (prefixLaw μ X n).real {w₀} := fun w hw ↦
    ExchangeableAt.prefixLaw_real_singleton_eq_of_trueCount_eq h hX
      ((Finset.mem_filter.mp hw).2.trans hw₀.symm)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_filter_trueCount_eq]

end WordCountInvariance

private lemma prefixLaw_singleton_finCast
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ℕ → Ω → α) {m m' : ℕ} (hm : m = m') (w : Fin m' → α) :
    TauCeti.Probability.prefixLaw μ X m {w ∘ Fin.cast hm} =
      TauCeti.Probability.prefixLaw μ X m' {w} := by subst hm; rfl

/-- Iterated forward-difference formula for an exchangeable Boolean process on a finite measure
space: `(-1)^r (Δ^r m^{(X)})_k = (P_{X, k + r})_ℝ({w^{(k, r)}})`. -/
theorem neg_one_pow_mul_fwdDiff_iter_binarySuccessMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → Bool} (hX : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ m, AEMeasurable (X m) μ) (r k : ℕ) :
    (-1 : ℝ) ^ r * (fwdDiff 1)^[r] (binarySuccessMoment μ X) k =
      (TauCeti.Probability.prefixLaw μ X (k + r)).real {canonicalSplitWord k r} := by
  induction r generalizing k with
  | zero => simp [binarySuccessMoment_eq_measureReal, canonicalSplitWord_zero_right]
  | succ r ih =>
    have hproj_eq : (TauCeti.Probability.prefixLaw μ X (k + r + 1)).map
        (fun u : Fin (k + r + 1) → Bool ↦ fun i : Fin (k + r) ↦ u i.castSucc) =
          TauCeti.Probability.prefixLaw μ X (k + r) :=
      TauCeti.Probability.map_prefixLaw_castLE μ (Nat.le_succ (k + r)) fun i ↦ hX_meas i.val
    have hproj_meas :
        Measurable fun u : Fin (k + r + 1) → Bool ↦ fun i : Fin (k + r) ↦ u i.castSucc :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    let u₀ : Fin (k + r + 1) → Bool := Fin.snoc (canonicalSplitWord k r) false
    let u₁ : Fin (k + r + 1) → Bool := Fin.snoc (canonicalSplitWord k r) true
    have hpre : (fun u : Fin (k + r + 1) → Bool ↦ fun i : Fin (k + r) ↦ u i.castSucc) ⁻¹'
        {canonicalSplitWord k r} = {u₀, u₁} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
      refine ⟨fun hu ↦ ?_, ?_⟩
      · have hsnoc : u = Fin.snoc (fun i : Fin (k + r) ↦ u i.castSucc) (u (Fin.last (k + r))) :=
          (Fin.snoc_init_self u).symm
        rw [hu] at hsnoc
        cases hb : u (Fin.last (k + r))
        · exact Or.inl (by simpa [u₀, hb] using hsnoc)
        · exact Or.inr (by simpa [u₁, hb] using hsnoc)
      · rintro (rfl | rfl) <;> ext i <;> simp [u₀, u₁]
    have hu_ne : u₀ ≠ u₁ := fun hcon ↦ by
      have hlast := congrFun hcon (Fin.last (k + r)); simp [u₀, u₁] at hlast
    have hsplit : (TauCeti.Probability.prefixLaw μ X (k + r)).real {canonicalSplitWord k r} =
        (TauCeti.Probability.prefixLaw μ X (k + r + 1)).real {u₀} +
          (TauCeti.Probability.prefixLaw μ X (k + r + 1)).real {u₁} := by
      rw [← hproj_eq, map_measureReal_apply hproj_meas (measurableSet_singleton _), hpre,
        Set.insert_eq, measureReal_union (Set.disjoint_singleton.mpr hu_ne)
          (measurableSet_singleton u₁)]
    have hu₀ : u₀ = canonicalSplitWord k (r + 1) := snoc_canonicalSplitWord_false k r
    have hm_arith : k + r + 1 = (k + 1) + r := by omega
    have hu₁_mass : (TauCeti.Probability.prefixLaw μ X (k + r + 1)).real {u₁} =
        (TauCeti.Probability.prefixLaw μ X ((k + 1) + r)).real {canonicalSplitWord (k + 1) r} := by
      let v : Fin (k + r + 1) → Bool := canonicalSplitWord (k + 1) r ∘ Fin.cast hm_arith
      have htc : trueCount u₁ = trueCount v := by simp [u₁, v, trueCount_comp_finCast]
      rw [ExchangeableAt.prefixLaw_real_singleton_eq_of_trueCount_eq (hX.exchangeableAt (k + r + 1))
        (fun i ↦ hX_meas i.val) htc]
      simp only [measureReal_def, v, prefixLaw_singleton_finCast μ X hm_arith]
    rw [hu₀, hu₁_mass, ← ih k, ← ih (k + 1)] at hsplit
    change (-1 : ℝ) ^ (r + 1) * (fwdDiff 1)^[r + 1] (binarySuccessMoment μ X) k =
      (TauCeti.Probability.prefixLaw μ X (k + r + 1)).real {canonicalSplitWord k (r + 1)}
    rw [Function.iterate_succ_apply', fwdDiff, show (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) by
      rw [pow_succ]; ring]
    linarith

/-- For any exchangeable `Bool`-valued process on a finite measure space with a.e.-measurable
coordinates, `binarySuccessMoment μ X` is completely monotone. -/
theorem isCompletelyMonotoneSeq_binarySuccessMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → Bool} (hX : TauCeti.Probability.Exchangeable μ X)
    (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    TauCeti.IsCompletelyMonotoneSeq (binarySuccessMoment μ X) :=
  TauCeti.isCompletelyMonotoneSeq_iff.mpr fun r k ↦ by
    rw [neg_one_pow_mul_fwdDiff_iter_binarySuccessMoment hX hX_meas r k]; exact measureReal_nonneg

/-- Deterministic impulse path `(true, false, false, …)` on `ℕ → Bool`. -/
@[expose] def impulseBoolPath : ℕ → Bool := fun m ↦ decide (m = 0)

/-- Definitional expansion of `impulseBoolPath`. -/
theorem impulseBoolPath_def : impulseBoolPath = fun m ↦ decide (m = 0) := rfl

/-- Coordinatewise evaluation of `impulseBoolPath` at time `m : ℕ`. -/
@[simp, grind =] theorem impulseBoolPath_apply (m : ℕ) : impulseBoolPath m = decide (m = 0) := rfl

/-- The success-run moments of `Measure.dirac impulseBoolPath` are `(1, 1, 0, 0, …)`. -/
@[simp, grind =] theorem binarySuccessMoment_dirac_impulseBoolPath (k : ℕ) :
    binarySuccessMoment (Measure.dirac impulseBoolPath) (fun m x ↦ x m) k =
      if k ≤ 1 then 1 else 0 := by
  rw [binarySuccessMoment_def,
    TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun m ↦ (measurable_pi_apply m.val).aemeasurable),
    Measure.dirac_apply' _ (measurableSet_cylinder_bool (fun _ : Fin k ↦ true))]
  by_cases hk : k ≤ 1
  · have hmem : impulseBoolPath ∈ {x : ℕ → Bool | ∀ i : Fin k, x i.val = true} := fun i ↦ by
      have hi0 : i.val = 0 := by omega
      simp [hi0]
    simp [hk, hmem]
  · have hnot : impulseBoolPath ∉ {x : ℕ → Bool | ∀ i : Fin k, x i.val = true} := fun hmem ↦ by
      have h1 := hmem ⟨1, by omega⟩; simp at h1
    simp [hk, hnot]

/-- The deterministic impulse measure `Measure.dirac impulseBoolPath` is not an exchangeable path
law on `ℕ → Bool`. -/
theorem not_exchangeableLaw_dirac_impulseBoolPath :
    ¬ TauCeti.Probability.ExchangeableLaw (Measure.dirac impulseBoolPath) := by
  intro hexch
  have hswap := hexch.map_permReindex (Equiv.swap 0 1)
  have hmeas : Measurable (TauCeti.Probability.permReindex (α := Bool) (Equiv.swap 0 1)) :=
    TauCeti.Probability.measurable_reindex (Equiv.swap 0 1)
  rw [Measure.map_dirac' hmeas] at hswap
  have hval := congrArg (fun ρ : Measure (ℕ → Bool) ↦ ρ {impulseBoolPath}) hswap
  have hne : TauCeti.Probability.permReindex (Equiv.swap 0 1) impulseBoolPath ≠ impulseBoolPath :=
    fun hcon ↦ by have h0 := congrFun hcon 0; simp at h0
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at hval

/-- The binary success-run sequence of `Measure.dirac impulseBoolPath` fails complete monotonicity
at order `r = 2`, index `k = 0`. -/
theorem not_isCompletelyMonotoneSeq_binarySuccessMoment_dirac_impulseBoolPath :
    ¬ TauCeti.IsCompletelyMonotoneSeq
        (binarySuccessMoment (Measure.dirac impulseBoolPath) (fun m x ↦ x m)) := by
  intro hcm
  have h20 := TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum.mp hcm 2 0
  simp [Finset.sum_range_succ] at h20

/-! ### 3. Binary de Finetti--Hausdorff representation and Giry correspondence -/

/-- `evalTrueUnit` is a left inverse to `TauCeti.Probability.coinKernel`. -/
@[simp, grind =] theorem evalTrueUnit_coinKernel (p : unitInterval) :
    evalTrueUnit (TauCeti.Probability.coinKernel p) = p := by
  ext; rw [coe_evalTrueUnit, TauCeti.Probability.coinKernel_apply_true, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal]

/-- `TauCeti.Probability.coinKernel` is a left inverse to `evalTrueUnit`. -/
@[simp, grind =] theorem coinKernel_evalTrueUnit (Q : ProbabilityMeasure Bool) :
    TauCeti.Probability.coinKernel (evalTrueUnit Q) = Q := by
  apply ProbabilityMeasure.toMeasure_injective; refine Measure.ext_of_singleton fun b ↦ ?_
  cases b
  · have h1 := one_sub_coe_evalTrueUnit Q
    have h2 := one_sub_coe_evalTrueUnit (TauCeti.Probability.coinKernel (evalTrueUnit Q))
    rw [evalTrueUnit_coinKernel] at h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by linarith)
  · rw [TauCeti.Probability.coinKernel_apply_true]
    refine (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top (measure_ne_top _ _)).mp ?_
    rw [ENNReal.coe_toReal, unitInterval.coe_toNNReal, coe_evalTrueUnit]

/-- Giry Bernoulli measurable isomorphism `unitInterval ≃ᵐ ProbabilityMeasure Bool` pairing
`TauCeti.Probability.coinKernel` with `evalTrueUnit`. -/
@[expose] noncomputable def coinKernelMeasurableEquiv :
    unitInterval ≃ᵐ ProbabilityMeasure Bool where
  toFun := TauCeti.Probability.coinKernel
  invFun := evalTrueUnit
  left_inv := evalTrueUnit_coinKernel
  right_inv := coinKernel_evalTrueUnit
  measurable_toFun := TauCeti.Probability.measurable_coinKernel
  measurable_invFun := measurable_evalTrueUnit

/-- The underlying map of `coinKernelMeasurableEquiv` is `TauCeti.Probability.coinKernel`. -/
theorem coinKernelMeasurableEquiv_def :
    ⇑coinKernelMeasurableEquiv = TauCeti.Probability.coinKernel := rfl

/-- Applying `coinKernelMeasurableEquiv` to `p : unitInterval` yields `coinKernel p`. -/
@[simp, grind =] theorem coinKernelMeasurableEquiv_apply (p : unitInterval) :
    coinKernelMeasurableEquiv p = TauCeti.Probability.coinKernel p := rfl

/-- Applying `coinKernelMeasurableEquiv.symm` to `Q : ProbabilityMeasure Bool` yields
`evalTrueUnit Q`. -/
@[simp, grind =] theorem coinKernelMeasurableEquiv_symm_apply (Q : ProbabilityMeasure Bool) :
    coinKernelMeasurableEquiv.symm Q = evalTrueUnit Q := rfl

section BinaryHausdorff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}

/-- Under exchangeability on a finite measure space, every finite-prefix word probability equals the
Bernoulli polynomial moment `∫ p^k (1 - p)^{n - k} dν(p)` against
`TauCeti.hausdorffMeasure (binarySuccessMoment μ X)`. -/
theorem prefixLaw_real_singleton_eq_integral_hausdorffMeasure [IsFiniteMeasure μ]
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ m, AEMeasurable (X m) μ)
    (n : ℕ) (w : Fin n → Bool) :
    (TauCeti.Probability.prefixLaw μ X n).real {w} =
      ∫ p : unitInterval, (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w)
        ∂TauCeti.hausdorffMeasure (binarySuccessMoment μ X) := by
  let k := trueCount w; let r := n - k
  have hn_eq : n = k + r := (Nat.add_sub_of_le (trueCount_le w)).symm
  have hcm := isCompletelyMonotoneSeq_binarySuccessMoment hX hX_meas
  let ν := TauCeti.hausdorffMeasure (binarySuccessMoment μ X)
  have hword : (TauCeti.Probability.prefixLaw μ X n).real {w} =
      (TauCeti.Probability.prefixLaw μ X (k + r)).real {canonicalSplitWord k r} := by
    let w₀ : Fin n → Bool := canonicalSplitWord k r ∘ Fin.cast hn_eq
    have htc : trueCount w = trueCount w₀ := by simp [k, w₀, trueCount_comp_finCast]
    rw [ExchangeableAt.prefixLaw_real_singleton_eq_of_trueCount_eq (hX.exchangeableAt n)
      (fun i ↦ hX_meas i.val) htc]
    simp only [measureReal_def, w₀, prefixLaw_singleton_finCast μ X hn_eq]
  rw [hword, ← neg_one_pow_mul_fwdDiff_iter_binarySuccessMoment hX hX_meas r k,
    TauCeti.neg_one_pow_mul_fwdDiff_iter_one_eq_sum]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ j * (r.choose j : ℝ) * binarySuccessMoment μ X (k + j) =
        ∫ p : unitInterval, (-1 : ℝ) ^ j * (r.choose j : ℝ) * (p : ℝ) ^ (k + j) ∂ν := fun j _ ↦ by
    rw [← TauCeti.integral_pow_hausdorffMeasure hcm (k + j), integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun j _ ↦
    ((continuous_subtypeVal.pow (k + j)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  change (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) * (p : ℝ) ^ (k + j)) =
    (p : ℝ) ^ k * (1 - (p : ℝ)) ^ r
  rw [show (1 - (p : ℝ)) ^ r = (-(p : ℝ) + 1) ^ r by ring, add_pow (-(p : ℝ)) 1 r,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, neg_eq_neg_one_mul (p : ℝ), mul_pow, one_pow, mul_one]; ring

/-- Binary de Finetti--Hausdorff equivalence: on a finite measure space, a `Bool`-valued process
with a.e.-measurable coordinates is exchangeable if and only if its prefix singleton masses admit a
Bernoulli integral representation against a finite Borel measure on `unitInterval`. -/
theorem exchangeable_bool_iff_exists_finiteMeasure_unitInterval [IsFiniteMeasure μ]
    (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    TauCeti.Probability.Exchangeable μ X ↔
      ∃ ν : Measure unitInterval, IsFiniteMeasure ν ∧
        ∀ (n : ℕ) (w : Fin n → Bool),
          (TauCeti.Probability.prefixLaw μ X n).real {w} =
            ∫ p : unitInterval,
              (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w) ∂ν := by
  refine ⟨fun hX ↦ ⟨TauCeti.hausdorffMeasure (binarySuccessMoment μ X), inferInstance,
    prefixLaw_real_singleton_eq_integral_hausdorffMeasure hX hX_meas⟩, ?_⟩
  rintro ⟨ν, _hν_fin, hrep⟩; intro n σ
  let e : (Fin n → Bool) ≃ᵐ (Fin n → Bool) := MeasurableEquiv.arrowCongr' σ.symm (.refl Bool)
  have he : ⇑e = fun x : Fin n → Bool ↦ fun i : Fin n ↦ x (σ i) := rfl
  have hmap : TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ (σ i).val) =
      (TauCeti.Probability.prefixLaw μ X n).map e := by
    rw [he, TauCeti.Probability.prefixLaw_def,
      TauCeti.Probability.map_blockLaw_reindex μ (fun i : Fin n ↦ i.val) σ
        (fun j ↦ hX_meas j.val)]; rfl
  rw [hmap]; refine Measure.ext_of_singleton fun w ↦ ?_
  have hpre : e ⁻¹' {w} = {w ∘ σ.symm} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, he, Function.comp_apply]
    exact ⟨fun hx i ↦ by simpa using hx (σ.symm i), fun hx i ↦ by simpa using hx (σ i)⟩
  rw [e.map_apply, hpre, ← ofReal_measureReal (s := {w ∘ σ.symm}),
    ← ofReal_measureReal (s := {w}), hrep n (w ∘ σ.symm), hrep n w, trueCount_comp_equiv σ.symm w]

/-- Any finite Borel measure `ν` on `unitInterval` representing all prefix word probabilities of
`(μ, X)` coincides with `TauCeti.hausdorffMeasure (binarySuccessMoment μ X)`. -/
theorem eq_hausdorffMeasure_binarySuccessMoment_of_prefixLaw
    {ν : Measure unitInterval} [IsFiniteMeasure ν]
    (hν : ∀ (n : ℕ) (w : Fin n → Bool),
      (TauCeti.Probability.prefixLaw μ X n).real {w} =
        ∫ p : unitInterval, (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w) ∂ν) :
    ν = TauCeti.hausdorffMeasure (binarySuccessMoment μ X) := by
  refine TauCeti.eq_hausdorffMeasure ν
    (TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun k ↦ ?_⟩)
  simpa [binarySuccessMoment_eq_measureReal] using (hν k (fun _ : Fin k ↦ true)).symm

/-- Unique regular Borel representing measure on `unitInterval` for an exchangeable Boolean process
on a finite measure space. -/
theorem existsUnique_regular_unitInterval_of_exchangeable [IsFiniteMeasure μ]
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    ∃! ν : Measure unitInterval, ν.Regular ∧
      ∀ (n : ℕ) (w : Fin n → Bool),
        (TauCeti.Probability.prefixLaw μ X n).real {w} =
          ∫ p : unitInterval,
            (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w) ∂ν := by
  refine ⟨TauCeti.hausdorffMeasure (binarySuccessMoment μ X),
    ⟨inferInstance, prefixLaw_real_singleton_eq_integral_hausdorffMeasure hX hX_meas⟩, ?_⟩
  rintro ν' ⟨hreg', hrep'⟩; have : ν'.Regular := hreg'
  exact eq_hausdorffMeasure_binarySuccessMoment_of_prefixLaw hrep'

/-- The total real mass of `TauCeti.hausdorffMeasure (binarySuccessMoment μ X)` equals
`μ.real Set.univ`. -/
theorem hausdorffMeasure_binarySuccessMoment_real_univ [IsFiniteMeasure μ]
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    (TauCeti.hausdorffMeasure (binarySuccessMoment μ X)).real Set.univ = μ.real Set.univ := by
  rw [TauCeti.hausdorffMeasure_real_univ (isCompletelyMonotoneSeq_binarySuccessMoment hX hX_meas),
    binarySuccessMoment_zero]

/-- When `μ` is a probability measure and `X` is exchangeable with a.e.-measurable coordinates,
`TauCeti.hausdorffMeasure (binarySuccessMoment μ X)` is a probability measure on `unitInterval`. -/
theorem isProbabilityMeasure_hausdorffMeasure_binarySuccessMoment [IsProbabilityMeasure μ]
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    IsProbabilityMeasure (TauCeti.hausdorffMeasure (binarySuccessMoment μ X)) := by
  rw [TauCeti.isProbabilityMeasure_hausdorffMeasure_iff
    (isCompletelyMonotoneSeq_binarySuccessMoment hX hX_meas), binarySuccessMoment_zero,
    probReal_univ]

/-- Pushing the canonical `TauCeti.Probability.deFinettiMeasure μ X` forward along `evalTrueUnit`
recovers `TauCeti.hausdorffMeasure (binarySuccessMoment μ X)`. -/
theorem map_evalTrueUnit_deFinettiMeasure_eq_hausdorffMeasure [IsProbabilityMeasure μ]
    (hX : TauCeti.Probability.Exchangeable μ X) (hX_meas : ∀ m, Measurable (X m)) :
    ((TauCeti.Probability.deFinettiMeasure μ X : Measure (ProbabilityMeasure Bool)).map
        evalTrueUnit) = TauCeti.hausdorffMeasure (binarySuccessMoment μ X) := by
  set π : Measure (ProbabilityMeasure Bool) :=
    (TauCeti.Probability.deFinettiMeasure μ X : Measure (ProbabilityMeasure Bool))
  refine TauCeti.eq_hausdorffMeasure (π.map evalTrueUnit)
    (TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun k ↦ ?_⟩)
  have hpath := TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable
    hX hX_meas
  have hpref := TauCeti.Probability.map_prefixProj_pathLaw μ
    (AEMeasurable.of_eval fun m ↦ (hX_meas m).aemeasurable) k
  have hsing : ({fun _ : Fin k ↦ true} : Set (Fin k → Bool)) =
      Set.univ.pi (fun _ : Fin k ↦ ({true} : Set Bool)) := by ext w; simp [funext_iff]
  have hp : TauCeti.Probability.prefixProj Bool k = fun x (i : Fin k) ↦ x i.val := rfl
  have hmass : TauCeti.Probability.prefixLaw μ X k {fun _ ↦ true} =
      ∫⁻ Q : ProbabilityMeasure Bool, ((Q : Measure Bool) {true}) ^ k ∂π := by
    rw [← hpref, hpath, hsing, hp, TauCeti.MeasureTheory.map_prefixProj_bind_infinitePi_pi π
      (fun _ : Fin k ↦ ({true} : Set Bool)) (fun _ ↦ measurableSet_singleton true)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_meas : AEMeasurable (fun Q : ProbabilityMeasure Bool ↦
      ((Q : Measure Bool) {true}) ^ k) π :=
    (((Measure.measurable_coe (measurableSet_singleton true)).comp
      measurable_subtypeVal).pow_const k).aemeasurable
  have hpow_lt_top : ∀ᵐ (Q : ProbabilityMeasure Bool) ∂π, ((Q : Measure Bool) {true}) ^ k < ⊤ :=
    .of_forall fun Q ↦ ENNReal.pow_lt_top (measure_lt_top (Q : Measure Bool) _)
  rw [binarySuccessMoment_def, hmass, ← integral_toReal hpow_meas hpow_lt_top,
    integral_map measurable_evalTrueUnit.aemeasurable (f := fun x : unitInterval ↦ (x : ℝ) ^ k)
      (continuous_subtypeVal.pow k).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun Q ↦ ?_)
  dsimp only; rw [ENNReal.toReal_pow, coe_evalTrueUnit]

end BinaryHausdorff

/-! ### 4. Pólya urn cylinder formula, Beta--binomial marginals, rule of succession, and limit -/

private lemma beta_add_nat_left_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    ProbabilityTheory.beta (u + k) v / ProbabilityTheory.beta u v =
      (∏ i ∈ Finset.range k, (u + i)) / (∏ i ∈ Finset.range k, (u + v + i)) := by
  induction k with
  | zero => simp [(ProbabilityTheory.beta_pos hu hv).ne']
  | succ k ih =>
    have hstep : ProbabilityTheory.beta (u + ((k + 1 : ℕ) : ℝ)) v =
        (u + k) / (u + v + k) * ProbabilityTheory.beta (u + k) v := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)]; congr 2; ring
    have hp : (∏ i ∈ Finset.range k, (u + v + (i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    rw [hstep, mul_div_assoc, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    field_simp [hp, (by positivity : u + v + (k : ℝ) ≠ 0)]

private lemma beta_add_nat_div_eq_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ) :
    ProbabilityTheory.beta (a + k) (b + m) / ProbabilityTheory.beta a b =
      (∏ i ∈ Finset.range k, (a + i)) * (∏ j ∈ Finset.range m, (b + j)) /
        (∏ r ∈ Finset.range (k + m), (a + b + r)) := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  have h1 := beta_add_nat_left_div ha hb k; have h2 := beta_add_nat_left_div hb hak m
  rw [ProbabilityTheory.beta_comm (b + m) (a + k), ProbabilityTheory.beta_comm b (a + k)] at h2
  have hmul : ProbabilityTheory.beta (a + k) (b + m) / ProbabilityTheory.beta a b =
      (ProbabilityTheory.beta (a + k) b / ProbabilityTheory.beta a b) *
        (ProbabilityTheory.beta (a + k) (b + m) / ProbabilityTheory.beta (a + k) b) := by
    field_simp [(ProbabilityTheory.beta_pos hak hb).ne', (ProbabilityTheory.beta_pos ha hb).ne']
  rw [hmul, h1, h2, ← mul_div_mul_comm, Finset.prod_range_add]
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring

private lemma infinitePi_coinKernel_real_cylinder (p : unitInterval) {n : ℕ} (w : Fin n → Bool) :
    (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)).real
        {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} =
      (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w) := by
  have hcyl : {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} =
      (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) ⁻¹'
        (Set.univ.pi fun i : Fin n ↦ ({w i} : Set Bool)) := by ext x; simp
  have hproj : Measurable fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [measureReal_def, hcyl,
    ← Measure.map_apply hproj (MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (w i)),
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (TauCeti.Probability.coinKernel p) n,
    Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ∀ i : Fin n, ((TauCeti.Probability.coinKernel p : Measure Bool) {w i}).toReal =
      if w i = true then (p : ℝ) else 1 - (p : ℝ) := fun i ↦ by
    cases hw : w i
    · rw [← one_sub_coe_evalTrueUnit, evalTrueUnit_coinKernel]; simp
    · rw [TauCeti.Probability.coinKernel_apply_true, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal]; simp
  simp_rw [hfactor]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i ↦ w i = true)]
  have htrue : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ trueCount w := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, trueCount_def]
  have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (n - trueCount w) := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const]
    have hf : (Finset.univ.filter fun i : Fin n ↦ ¬ w i = true) =
        Finset.univ.filter fun i : Fin n ↦ w i = false := by ext i; simp [Bool.not_eq_true]
    rw [hf, card_filter_false_eq_sub_trueCount]
  rw [htrue, hfalse]

section PolyaUrn

variable {a b : ℝ}

/-- Euler Beta cylinder formula for `polyaUrnMeasure a b` (`0 < a`, `0 < b`). -/
theorem polyaUrnMeasure_real_cylinder_eq_beta_div
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    (polyaUrnMeasure a b).real {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} =
      ProbabilityTheory.beta (a + trueCount w) (b + (n - trueCount w : ℕ)) /
        ProbabilityTheory.beta a b := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  let ν : Measure unitInterval :=
    (ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)
  have hcyl_meas := measurableSet_cylinder_bool w
  rw [polyaUrnMeasure_eq_bind ha hb, measureReal_def,
    Measure.bind_apply hcyl_meas measurable_coinKernel_infinitePi.aemeasurable]
  have hf_meas : AEMeasurable
      (fun p : unitInterval ↦
        (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool))
          {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i}) ν :=
    ((Measure.measurable_coe hcyl_meas).comp measurable_coinKernel_infinitePi).aemeasurable
  rw [← integral_toReal hf_meas (.of_forall fun p ↦ measure_lt_top _ _)]
  simp_rw [← measureReal_def, infinitePi_coinKernel_real_cylinder]
  rw [integral_map hproj.aemeasurable (by fun_prop)]
  have hae : (fun x : ℝ ↦ (Set.projIcc 0 1 zero_le_one x : ℝ) ^ trueCount w *
        (1 - (Set.projIcc 0 1 zero_le_one x : ℝ)) ^ (n - trueCount w)) =ᵐ[betaMeasure a b]
      fun x : ℝ ↦ x ^ trueCount w * (1 - x) ^ (n - trueCount w) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with x hx
    simp only [Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩]
  rw [integral_congr_ae hae]
  simpa only [Real.rpow_natCast] using
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _))

/-- Euler Beta singleton formula for `prefixLaw (polyaUrnMeasure a b)` (`0 < a`, `0 < b`). -/
theorem prefixLaw_polyaUrnMeasure_real_singleton_eq_beta_div
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    (TauCeti.Probability.prefixLaw (polyaUrnMeasure a b) (fun m x ↦ x m) n).real {w} =
      ProbabilityTheory.beta (a + trueCount w) (b + (n - trueCount w : ℕ)) /
        ProbabilityTheory.beta a b := by
  rw [measureReal_def, TauCeti.Probability.prefixLaw_singleton_eq_measure
    (fun m ↦ (measurable_pi_apply m.val).aemeasurable) w, ← measureReal_def,
    polyaUrnMeasure_real_cylinder_eq_beta_div ha hb w]

/-- Rising-factorial cylinder formula for `polyaUrnMeasure a b` (`0 < a`, `0 < b`). -/
theorem polyaUrnMeasure_real_cylinder_eq_prod_div
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    (polyaUrnMeasure a b).real {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} =
      (∏ i ∈ Finset.range (trueCount w), (a + i)) *
          (∏ j ∈ Finset.range (n - trueCount w), (b + j)) /
        (∏ r ∈ Finset.range n, (a + b + r)) := by
  rw [polyaUrnMeasure_real_cylinder_eq_beta_div ha hb w,
    beta_add_nat_div_eq_prod ha hb (trueCount w) (n - trueCount w),
    Nat.add_sub_of_le (trueCount_le w)]

/-- Rising-factorial singleton formula for `prefixLaw (polyaUrnMeasure a b)` (`0 < a`, `0 < b`). -/
theorem prefixLaw_polyaUrnMeasure_real_singleton_eq_prod_div
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    (TauCeti.Probability.prefixLaw (polyaUrnMeasure a b) (fun m x ↦ x m) n).real {w} =
      (∏ i ∈ Finset.range (trueCount w), (a + i)) *
          (∏ j ∈ Finset.range (n - trueCount w), (b + j)) /
        (∏ r ∈ Finset.range n, (a + b + r)) := by
  rw [prefixLaw_polyaUrnMeasure_real_singleton_eq_beta_div ha hb w,
    beta_add_nat_div_eq_prod ha hb (trueCount w) (n - trueCount w),
    Nat.add_sub_of_le (trueCount_le w)]

/-- Every finite Boolean cylinder has strictly positive real mass under `polyaUrnMeasure a b`
for `0 < a` and `0 < b`. -/
theorem polyaUrnMeasure_real_cylinder_pos
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    0 < (polyaUrnMeasure a b).real {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i} := by
  rw [polyaUrnMeasure_real_cylinder_eq_beta_div ha hb w]
  exact div_pos (ProbabilityTheory.beta_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _))) (ProbabilityTheory.beta_pos ha hb)

/-- Every `n`-prefix word has strictly positive real mass under `polyaUrnMeasure a b` (`0 < a`,
`0 < b`). -/
theorem prefixLaw_polyaUrnMeasure_real_singleton_pos
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    0 < (TauCeti.Probability.prefixLaw (polyaUrnMeasure a b) (fun m x ↦ x m) n).real {w} := by
  rw [prefixLaw_polyaUrnMeasure_real_singleton_eq_beta_div ha hb w]
  exact div_pos (ProbabilityTheory.beta_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _))) (ProbabilityTheory.beta_pos ha hb)

/-- Pushforward of `polyaUrnMeasure a b` under the `n`-prefix success-count map equals
`TauCeti.Probability.betaBinomialMeasure n a b`. -/
theorem map_trueCount_polyaUrnMeasure (n : ℕ) (a b : ℝ) :
    (polyaUrnMeasure a b).map (fun x : ℕ → Bool ↦ trueCount (fun i : Fin n ↦ x i.val)) =
      TauCeti.Probability.betaBinomialMeasure n a b := by
  by_cases hab : 0 < a ∧ 0 < b
  · rcases hab with ⟨ha, hb⟩
    have : IsProbabilityMeasure (polyaUrnMeasure a b) := isProbabilityMeasure_polyaUrnMeasure ha hb
    have : IsProbabilityMeasure (TauCeti.Probability.betaBinomialMeasure n a b) :=
      TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb n
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [← ofReal_measureReal (s := {k}), ← ofReal_measureReal (s := {k})]; congr 1
    have hlhs : ((polyaUrnMeasure a b).map
          (fun x : ℕ → Bool ↦ trueCount (fun i : Fin n ↦ x i.val))).real {k} =
        (TauCeti.Probability.prefixLaw (polyaUrnMeasure a b) (fun m x ↦ x m) n).real
          {w : Fin n → Bool | trueCount w = k} := by
      have hcomp : (fun x : ℕ → Bool ↦ trueCount (fun i : Fin n ↦ x i.val)) =
          (trueCount (n := n)) ∘ (fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val) := rfl
      rw [hcomp, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        ← Measure.map_map (measurable_of_countable (trueCount (n := n)))
          (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val),
        map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton k)]; rfl
    rw [hlhs, TauCeti.Probability.betaBinomialMeasure_real_singleton ha hb n k]
    by_cases hk : k ≤ n
    · rw [ExchangeableAt.prefixLaw_real_setOf_trueCount_eq
          ((exchangeable_polyaUrnMeasure a b).exchangeableAt n)
          (fun i ↦ (measurable_pi_apply i.val).aemeasurable) hk,
        prefixLaw_polyaUrnMeasure_real_singleton_eq_beta_div ha hb,
        trueCount_comp_finCast, trueCount_canonicalSplitWord, Nat.cast_sub hk, mul_div_assoc]
    · have hempty : {w : Fin n → Bool | trueCount w = k} = ∅ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hwk ↦ hk (hwk ▸ trueCount_le w)
      rw [hempty, measureReal_empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]; simp
  · rw [polyaUrnMeasure_eq_zero_of_invalid hab,
      TauCeti.Probability.betaBinomialMeasure_eq_zero_of_invalid hab, Measure.map_zero]

/-- Pólya one-step predictive probability formula: for `0 < a` and `0 < b`, conditional on observing
a prefix word `w : Fin n → Bool` with `k = trueCount w`, the probability that coordinate `n` is
`true` equals `(a + k) / (a + b + n)`. -/
theorem polyaUrnMeasure_predictive_true
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (w : Fin n → Bool) :
    ((polyaUrnMeasure a b).real {x : ℕ → Bool | (∀ i : Fin n, x i.val = w i) ∧ x n = true}) /
        ((polyaUrnMeasure a b).real {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i}) =
      (a + trueCount w) / (a + b + n) := by
  let w' : Fin (n + 1) → Bool := Fin.snoc w true
  have hset : {x : ℕ → Bool | (∀ i : Fin n, x i.val = w i) ∧ x n = true} =
      {x : ℕ → Bool | ∀ i : Fin (n + 1), x i.val = w' i} := by
    ext x; simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', w']; simp [Fin.val_castSucc]
  rw [hset, polyaUrnMeasure_real_cylinder_eq_prod_div ha hb w',
    polyaUrnMeasure_real_cylinder_eq_prod_div ha hb w]
  have htc : trueCount w' = trueCount w + 1 := by simp [w']
  rw [htc, Nat.succ_sub_succ_eq_sub, Finset.prod_range_succ, Finset.prod_range_succ]
  have hA : (∏ i ∈ Finset.range (trueCount w), (a + (i : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hB : (∏ j ∈ Finset.range (n - trueCount w), (b + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hC : (∏ r ∈ Finset.range n, (a + b + (r : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ by positivity
  field_simp [hA, hB, hC, (by positivity : a + b + (n : ℝ) ≠ 0)]

/-- Laplace's rule of succession (`a = 1`, `b = 1`): after observing `k = trueCount w` successes in
`n` trials under the uniform Beta--Bernoulli mixture `polyaUrnMeasure 1 1`, the conditional
probability of success on trial `n` equals `(k + 1) / (n + 2)`. -/
theorem laplace_rule_of_succession {n : ℕ} (w : Fin n → Bool) :
    ((polyaUrnMeasure 1 1).real {x : ℕ → Bool | (∀ i : Fin n, x i.val = w i) ∧ x n = true}) /
        ((polyaUrnMeasure 1 1).real {x : ℕ → Bool | ∀ i : Fin n, x i.val = w i}) =
      (trueCount w + 1 : ℝ) / (n + 2 : ℝ) := by
  rw [polyaUrnMeasure_predictive_true zero_lt_one zero_lt_one w]; ring

/-- Real `{0, 1}`-valued indicator of coordinate `m` on the Boolean path space `ℕ → Bool`. -/
@[expose] def boolIndicator (m : ℕ) (x : ℕ → Bool) : ℝ := if x m then 1 else 0

/-- Evaluation of the real coordinate indicator `boolIndicator m` at a Boolean path `x`. -/
@[simp, grind =]
theorem boolIndicator_apply (m : ℕ) (x : ℕ → Bool) : boolIndicator m x = if x m then 1 else 0 := rfl

/-- `boolIndicator m` is measurable on `ℕ → Bool`. -/
@[fun_prop] theorem measurable_boolIndicator (m : ℕ) : Measurable (boolIndicator m) :=
  (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp (measurable_pi_apply m)

private lemma memLp_boolIndicator (m : ℕ) (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] :
    MemLp (boolIndicator m) 2 μ := by
  refine MemLp.of_bound (measurable_boolIndicator m).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  cases hx : x m <;> simp [boolIndicator, hx]

private lemma integral_boolIndicator_polyaUrnMeasure (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∫ x, boolIndicator m x ∂polyaUrnMeasure a b = a / (a + b) := by
  have : IsProbabilityMeasure (polyaUrnMeasure a b) := isProbabilityMeasure_polyaUrnMeasure ha hb
  have hind : boolIndicator m = ({x : ℕ → Bool | x m = true}).indicator (1 : (ℕ → Bool) → ℝ) := by
    ext x; cases hx : x m <;> simp [boolIndicator, hx]
  have h1 : {x : ℕ → Bool | x m = true} =
      (fun x : ℕ → Bool ↦ fun _ : Fin 1 ↦ x m) ⁻¹' {fun _ : Fin 1 ↦ true} := by
    ext x; simp [funext_iff]
  have hmeas_set : MeasurableSet {x : ℕ → Bool | x m = true} := by
    rw [h1]; exact (Measurable.of_eval fun _ : Fin 1 ↦ measurable_pi_apply m)
      (measurableSet_singleton _)
  rw [hind, integral_indicator_one hmeas_set]
  have hmarg := (exchangeableLaw_polyaUrnMeasure a b).map_prefixProj_of_injective
    (fun _ : Fin 1 ↦ m) fun i j _ ↦ Subsingleton.elim i j
  have h0 : {x : ℕ → Bool | ∀ i : Fin 1, x i.val = true} =
      TauCeti.Probability.prefixProj Bool 1 ⁻¹' {fun _ : Fin 1 ↦ true} := by
    ext x; simp [funext_iff]
  have hm_eq : (polyaUrnMeasure a b).real {x : ℕ → Bool | x m = true} =
      (polyaUrnMeasure a b).real {x : ℕ → Bool | ∀ i : Fin 1, x i.val = true} := by
    rw [measureReal_def, measureReal_def, h1, h0,
      ← Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply m)
        (measurableSet_singleton _), hmarg,
      Measure.map_apply (TauCeti.Probability.measurable_prefixProj 1) (measurableSet_singleton _)]
  rw [hm_eq, polyaUrnMeasure_real_cylinder_eq_prod_div ha hb (fun _ : Fin 1 ↦ true)]; simp

/-- Exact covariance `cov[Y_0, Y_1; Π_{a, b}] = a b / ((a + b)^2 (a + b + 1))` of the first two
coordinate indicators under `polyaUrnMeasure a b` (`0 < a`, `0 < b`). -/
theorem covariance_boolIndicator_polyaUrnMeasure (ha : 0 < a) (hb : 0 < b) :
    cov[boolIndicator 0, boolIndicator 1; polyaUrnMeasure a b] =
      a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  have : IsProbabilityMeasure (polyaUrnMeasure a b) := isProbabilityMeasure_polyaUrnMeasure ha hb
  rw [ProbabilityTheory.covariance_eq_sub (memLp_boolIndicator 0 _) (memLp_boolIndicator 1 _),
    integral_boolIndicator_polyaUrnMeasure ha hb 0, integral_boolIndicator_polyaUrnMeasure ha hb 1]
  have hprod_ind : boolIndicator 0 * boolIndicator 1 =
      ({x : ℕ → Bool | ∀ i : Fin 2, x i.val = true}).indicator (1 : (ℕ → Bool) → ℝ) := by
    ext x; simp only [Pi.mul_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Fin.forall_fin_two, Fin.val_zero, Fin.val_one]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [boolIndicator, hx0, hx1]
  rw [hprod_ind, integral_indicator_one (measurableSet_cylinder_bool (fun _ : Fin 2 ↦ true)),
    polyaUrnMeasure_real_cylinder_eq_prod_div ha hb (fun _ : Fin 2 ↦ true)]
  simp only [trueCount_const_true, Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one,
    Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero,
    Nat.cast_one]
  field_simp [(by positivity : a + b ≠ 0), (by positivity : a + b + 1 ≠ 0)]; ring

/-- Strictly positive pairwise coordinate covariance under `polyaUrnMeasure a b` (`0 < a`,
`0 < b`). -/
theorem covariance_boolIndicator_polyaUrnMeasure_pos (ha : 0 < a) (hb : 0 < b) :
    0 < cov[boolIndicator 0, boolIndicator 1; polyaUrnMeasure a b] := by
  rw [covariance_boolIndicator_polyaUrnMeasure ha hb]; positivity

/-- For `0 < a` and `0 < b`, the coordinate projections on `ℕ → Bool` are exchangeable yet not
mutually independent under `polyaUrnMeasure a b`. -/
theorem not_iIndepFun_polyaUrnMeasure (ha : 0 < a) (hb : 0 < b) :
    ¬ ProbabilityTheory.iIndepFun (fun (m : ℕ) (x : ℕ → Bool) ↦ x m) (polyaUrnMeasure a b) := by
  have : IsProbabilityMeasure (polyaUrnMeasure a b) := isProbabilityMeasure_polyaUrnMeasure ha hb
  intro hind; have h01 := hind.indepFun (by decide : (0 : ℕ) ≠ 1)
  let φ : Bool → ℝ := fun c ↦ if c then 1 else 0
  have hind_ind : IndepFun (boolIndicator 0) (boolIndicator 1) (polyaUrnMeasure a b) :=
    h01.comp (measurable_of_countable φ) (measurable_of_countable φ)
  exact (covariance_boolIndicator_polyaUrnMeasure_pos ha hb).ne'
    (hind_ind.covariance_eq_zero (memLp_boolIndicator 0 _) (memLp_boolIndicator 1 _))

/-- Almost-sure empirical-frequency convergence of `polyaUrnMeasure a b` (`0 < a`, `0 < b`) to a
measurable limit variable `L : (ℕ → Bool) → ℝ` with law `ProbabilityTheory.betaMeasure a b`. -/
theorem exists_hasLaw_betaMeasure_tendsto_polyaUrnMeasure (ha : 0 < a) (hb : 0 < b) :
    ∃ L : (ℕ → Bool) → ℝ, Measurable L ∧
      ProbabilityTheory.HasLaw L (ProbabilityTheory.betaMeasure a b) (polyaUrnMeasure a b) ∧
      ∀ᵐ x ∂polyaUrnMeasure a b,
        Filter.Tendsto
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), boolIndicator i x)
          Filter.atTop (nhds (L x)) := by
  let ρ := polyaUrnMeasure a b
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_polyaUrnMeasure ha hb
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hcoord_meas : ∀ m : ℕ, Measurable fun x : ℕ → Bool ↦ x m := measurable_pi_apply
  obtain ⟨ν, hν, hlim⟩ := TauCeti.Probability.deFinetti_tendsto_empiricalMeasure_apply
    (exchangeable_polyaUrnMeasure a b) (fun m ↦ (hcoord_meas m).aemeasurable)
  let L : (ℕ → Bool) → ℝ := fun x ↦ (evalTrueUnit (ν x) : ℝ)
  have hL_meas : Measurable L :=
    measurable_subtypeVal.comp (measurable_evalTrueUnit.comp hν.measurable_directing)
  refine ⟨L, hL_meas, ⟨hL_meas.aemeasurable, ?_⟩, ?_⟩
  · have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
    let π : ProbabilityMeasure (ProbabilityMeasure Bool) :=
      ⟨((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).map
        TauCeti.Probability.coinKernel, inferInstance⟩
    have hπ_bary : TauCeti.Probability.pathLaw ρ (fun m x ↦ x m) =
        (π : Measure (ProbabilityMeasure Bool)).bind
          fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure Bool) := by
      rw [TauCeti.Probability.pathLaw_coord, ← Measure.deFinettiBarycenter_def]
      exact polyaUrnMeasure_eq_deFinettiBarycenter ha hb
    have hπ_eq_df := TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi
      hcoord_meas hπ_bary
    let π_ν : ProbabilityMeasure (ProbabilityMeasure Bool) := ⟨ρ.map ν, inferInstance⟩
    have hπν_bary : TauCeti.Probability.pathLaw ρ (fun m x ↦ x m) =
        (π_ν : Measure (ProbabilityMeasure Bool)).bind
          fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure Bool) :=
      TauCeti.Probability.pathLaw_eq_bind_infinitePi_of_mixedIIDWith
        (TauCeti.Probability.mixedIIDWith_of_conditionallyIIDWith hν)
    have hπν_eq_df := TauCeti.Probability.eq_deFinettiMeasure_of_pathLaw_eq_bind_infinitePi
      hcoord_meas hπν_bary
    have hmap_ν : ρ.map ν = (π : Measure (ProbabilityMeasure Bool)) :=
      congrArg ProbabilityMeasure.toMeasure (hπν_eq_df.trans hπ_eq_df.symm)
    have hL_comp : L = (Subtype.val : unitInterval → ℝ) ∘ evalTrueUnit ∘ ν := rfl
    rw [hL_comp, ← Measure.map_map measurable_subtypeVal
        (measurable_evalTrueUnit.comp hν.measurable_directing),
      ← Measure.map_map measurable_evalTrueUnit hν.measurable_directing, hmap_ν]
    change (((((ProbabilityTheory.betaMeasure a b).map (Set.projIcc 0 1 zero_le_one)).map
        TauCeti.Probability.coinKernel).map evalTrueUnit).map Subtype.val) =
      ProbabilityTheory.betaMeasure a b
    rw [Measure.map_map measurable_evalTrueUnit TauCeti.Probability.measurable_coinKernel,
      show evalTrueUnit ∘ TauCeti.Probability.coinKernel = id from funext evalTrueUnit_coinKernel,
      Measure.map_id, Measure.map_map measurable_subtypeVal hproj]
    have hae_id :
        ((Subtype.val : unitInterval → ℝ) ∘ Set.projIcc 0 1 zero_le_one) =ᵐ[betaMeasure a b]
          id := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with p hp
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩)
    rw [Measure.map_congr hae_id, Measure.map_id]
  · filter_upwards [hlim {true} (measurableSet_singleton true)] with x hx
    refine hx.congr' (.of_forall fun n ↦ ?_)
    rw [TauCeti.Probability.empiricalMeasure_apply_toReal (measurableSet_singleton true)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hxi : x i <;> simp [boolIndicator, hxi]

end PolyaUrn

end PaperLib.ProbabilityTheory
