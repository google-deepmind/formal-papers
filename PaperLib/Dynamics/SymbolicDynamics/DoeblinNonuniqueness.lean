module

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Dynamics.SymbolicDynamics.DoeblinExistence
import PaperLib.Dynamics.SymbolicDynamics.BHSBlockMeasure
import PaperLib.Dynamics.SymbolicDynamics.BHSSpinPropagation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Berger–Hoffman–Sidoravicius $\ell^{2+\epsilon}$ Non-Uniqueness and Conjugation Symmetry

Paper-independent non-uniqueness results, conjugation lemmas, base-case uniqueness,
regularity-sharpness counterexamples, and the unconditional proof of the
Berger–Hoffman–Sidoravicius (2018) $\ell^{2+\epsilon}$ non-uniqueness theorem on one-sided full
shifts under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Conjugation lemmas along the BHS coordinate spin-flip involution `bhsInvM`:
  preservation of `IsDoeblinMeasure` (`bhs_conj_map_bhsInvM_isDoeblinMeasure`), shift ergodicity
  (`bhs_conj_map_bhsInvM_ergodic`), and distinctness of the conjugate measure `νPos.map bhsInvM`
  via any BHS tail signature (`bhs_conj_map_bhsInvM_ne_of_tailSignature`).
* Unconditional base case (`emptyBHSRuleS := fun _ ↦ ∅`, `halfBHSBias := fun _ ↦ 1 / 2`)
  establishing `IsBHSRule`, `HasBHSBlockDecomposition`, and unique `g`-chain / Doeblin measure
  `bhsFairProductMeasure` under standard Lean axioms (`bhs_emptyRule_isBHSRule`,
  `bhs_emptyRule_hasBHSBlockDecomposition`, `bhs_emptyRule_unique_isGChain_and_doeblinMeasure`).
* Hypothesis-sharpness counterexample showing that dropping strict positivity
  (`IsRegularDoeblinFunction`) permits finite-range Doeblin functions on `ℕ → Bool`
  (`variation n g = 0` for `n ≥ 2`) with multiple ergodic Doeblin measures
  (`bool_nonregular_two_ergodic_doeblinMeasures`).
* Unconditional proof of `bhs_l2_plus_eps_nonuniqueness` (Berger–Hoffman–Sidoravicius 2018,
  Theorem 1 & Lemma 7) assembling the calibrated hierarchical rule `(bhsRuleS, bhsRuleXi)`,
  `HasBHSBlockDecomposition`, `IsBHSTailSignature`, and Krylov–Bogolyubov/Krein–Milman ergodic
  Doeblin measure existence, together with its two-measure corollaries.

## Main declarations

* `SymbolicDynamics.FullShift.bhs_conj_map_bhsInvM_isDoeblinMeasure`,
  `SymbolicDynamics.FullShift.bhs_conj_map_bhsInvM_ergodic`,
  `SymbolicDynamics.FullShift.bhs_conj_map_bhsInvM_ne_of_tailSignature`.
* `SymbolicDynamics.FullShift.emptyBHSRuleS`, `SymbolicDynamics.FullShift.halfBHSBias`,
  `SymbolicDynamics.FullShift.bhsFairProductMeasure`,
  `SymbolicDynamics.FullShift.bhs_emptyRule_isBHSRule`,
  `SymbolicDynamics.FullShift.bhs_emptyRule_hasBHSBlockDecomposition`,
  `SymbolicDynamics.FullShift.bhs_emptyRule_unique_isGChain_and_doeblinMeasure`.
* `SymbolicDynamics.FullShift.nonregularBoolDoeblin`,
  `SymbolicDynamics.FullShift.isDoeblinFunction_nonregularBoolDoeblin`,
  `SymbolicDynamics.FullShift.bool_nonregular_two_ergodic_doeblinMeasures`.
* `SymbolicDynamics.FullShift.bhs_l2_plus_eps_nonuniqueness`.
* `SymbolicDynamics.FullShift.bhs_exists_block_tail_witness`,
  `SymbolicDynamics.FullShift.bhs_exists_l2_plus_eps_nonunique_doeblinFunction`,
  `SymbolicDynamics.FullShift.bhs_exists_two_ergodic_doeblinMeasures`.

## References

* Noam Berger, Christopher Hoffman, and Vladas Sidoravicius, *Nonuniqueness for specifications in
  $\ell^{2+\epsilon}$*, Ergodic Theory and Dynamical Systems **38** (2018), no. 4, 1342–1352,
  doi:10.1017/etds.2016.101.
* Noam Berger, Diana Conache, Anders Johansson, Anders Öberg, *Doeblin measures: uniqueness and
  mixing properties*, arXiv:2303.13891 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace SymbolicDynamics.FullShift

/-! ### Conjugation Symmetry under `bhsInvM` (Standard Lean Axioms) -/

section BHSConjugation

private lemma measurable_bhsInvM :
    Measurable (bhsInvM : (ℕ → BHSAlphabet) → (ℕ → BHSAlphabet)) :=
  bhsInvM.continuous.measurable

private lemma dualTransferOp_map_bhsInvM {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (ν : Measure (ℕ → BHSAlphabet)) :
    dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction (ν.map bhsInvM) =
      (dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction ν).map bhsInvM := by
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  have hM_meas := measurable_bhsInvM
  ext s hs
  rw [Measure.map_apply hM_meas hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hM_meas hs),
    lintegral_dualTransferOp g hg (ν.map bhsInvM) (measurable_one.indicator hs),
    lintegral_dualTransferOp g hg ν (measurable_one.indicator (hM_meas hs)),
    lintegral_map _ hM_meas]
  · refine lintegral_congr fun x ↦ ?_
    let e : BHSAlphabet ≃ BHSAlphabet :=
      { toFun := fun a ↦ (a.1, !a.2)
        invFun := fun a ↦ (a.1, !a.2)
        left_inv := fun a ↦ by ext <;> simp
        right_inv := fun a ↦ by ext <;> simp }
    have hrew : ∀ a : BHSAlphabet,
        ENNReal.ofReal (g (prependSymbol a (bhsInvM x))) *
          s.indicator 1 (prependSymbol a (bhsInvM x)) =
        ENNReal.ofReal (g (prependSymbol (e a) x)) *
          (bhsInvM ⁻¹' s).indicator 1 (prependSymbol (e a) x) := by
      intro a
      have hp : prependSymbol a (bhsInvM x) = bhsInvM (prependSymbol (e a) x) := by
        ext i
        · cases i <;> rfl
        · cases i <;> simp [e]
      have hg_eq : g (prependSymbol a (bhsInvM x)) = g (prependSymbol (e a) x) := by
        rw [hp]
        exact bhsTransitionFun_bhsInvM S ξ (prependSymbol (e a) x)
      rw [hg_eq]
      congr 1
      rw [hp]
      rfl
    simp_rw [hrew]
    exact Equiv.sum_comp e fun b ↦
      ENNReal.ofReal (g (prependSymbol b x)) * (bhsInvM ⁻¹' s).indicator 1 (prependSymbol b x)
  · refine Finset.measurable_sum _ fun a _ ↦ ?_
    exact (ENNReal.measurable_ofReal.comp
      (hg.continuous.measurable.comp (measurable_prependSymbol a))).mul
      ((measurable_one.indicator hs).comp (measurable_prependSymbol a))

/-- Conjugate of a BHS Doeblin measure under `bhsInvM` is again a Doeblin measure. -/
theorem bhs_conj_map_bhsInvM_isDoeblinMeasure {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {νPos : Measure (ℕ → BHSAlphabet)}
    (hν : IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νPos) :
    IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction (νPos.map bhsInvM) := by
  have : IsProbabilityMeasure νPos := hν.1
  have hprob : IsProbabilityMeasure (νPos.map bhsInvM) :=
    ⟨by rw [Measure.map_apply measurable_bhsInvM MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨hprob, ?_⟩
  rw [dualTransferOp_map_bhsInvM hrule νPos, hν.2]

/-- Conjugate of a shift-ergodic measure on `ℕ → BHSAlphabet` under `bhsInvM` is shift-ergodic. -/
theorem bhs_conj_map_bhsInvM_ergodic {νPos : Measure (ℕ → BHSAlphabet)}
    (hErg : Ergodic (TauCeti.Probability.shift BHSAlphabet) νPos) :
    Ergodic (TauCeti.Probability.shift BHSAlphabet) (νPos.map bhsInvM) :=
  MeasurePreserving.ergodic_of_ergodic_semiconj
    ⟨measurable_bhsInvM, rfl⟩ hErg TauCeti.Probability.measurable_shift
    fun z ↦ congrFun bhsInvM_comp_shift z

/-- Under any `IsBHSTailSignature` `X` with `νPos {w | X w = 1} = 1`, the conjugate measure
`νPos.map bhsInvM` satisfies `(νPos.map bhsInvM) {w | X w = -1} = 1` and differs from `νPos`. -/
theorem bhs_conj_map_bhsInvM_ne_of_tailSignature
    {g : (ℕ → BHSAlphabet) → ℝ} {hg : IsDoeblinFunction g}
    {C : ℕ → (ℤ → Bool) → Finset ℤ} {X : (ℕ → BHSAlphabet) → ℤ}
    (hX : IsBHSTailSignature g hg C X) {νPos : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure νPos] (hpos : νPos {w | X w = 1} = 1) :
    νPos.map bhsInvM {w | X w = -1} = 1 ∧ νPos ≠ νPos.map bhsInvM := by
  have hX_meas : Measurable X := hX.1
  have hS_neg : MeasurableSet {w : ℕ → BHSAlphabet | X w = -1} :=
    hX_meas (measurableSet_singleton (-1 : ℤ))
  have hpre : bhsInvM ⁻¹' {w : ℕ → BHSAlphabet | X w = -1} = {w : ℕ → BHSAlphabet | X w = 1} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, hX.2.2.1 w]
    omega
  have hneg : νPos.map bhsInvM {w | X w = -1} = 1 := by
    rw [Measure.map_apply measurable_bhsInvM hS_neg, hpre, hpos]
  refine ⟨hneg, fun heq ↦ ?_⟩
  have hpos_neg : νPos {w | X w = -1} = 1 := by simpa [← heq] using hneg
  have hdisj : Disjoint {w : ℕ → BHSAlphabet | X w = 1} {w : ℕ → BHSAlphabet | X w = -1} := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    simp only [mem_ofPred_eq] at hw1 hw2
    omega
  have hunion : νPos ({w : ℕ → BHSAlphabet | X w = 1} ∪ {w : ℕ → BHSAlphabet | X w = -1}) = 2 := by
    rw [measure_union hdisj hS_neg, hpos, hpos_neg]
    norm_num
  have hle : νPos ({w : ℕ → BHSAlphabet | X w = 1} ∪ {w : ℕ → BHSAlphabet | X w = -1}) ≤ 1 := by
    simpa [measure_univ] using
      measure_mono (μ := νPos) (Set.subset_univ ({w | X w = 1} ∪ {w | X w = -1}))
  rw [hunion] at hle
  norm_num at hle

end BHSConjugation

/-! ### Unconditional Base Case and Regularity-Sharpness Counterexample -/

section BHSBaseAndSharpness

/-- Trivial empty dependency selector `S _ = ∅`. -/
@[expose] def emptyBHSRuleS : (ℕ → Bool) → Finset ℕ := fun _ ↦ ∅

/-- Definitional evaluation of `emptyBHSRuleS`. -/
@[simp]
theorem emptyBHSRuleS_apply (y : ℕ → Bool) : emptyBHSRuleS y = ∅ := rfl

theorem emptyBHSRuleS_def : emptyBHSRuleS = fun _ : ℕ → Bool ↦ (∅ : Finset ℕ) := rfl

/-- Constant fair bias `ξ _ = 1 / 2`. -/
@[expose] noncomputable def halfBHSBias : (ℕ → Bool) → ℝ := fun _ ↦ 1 / 2

/-- Definitional evaluation of `halfBHSBias`. -/
@[simp]
theorem halfBHSBias_apply (y : ℕ → Bool) : halfBHSBias y = 1 / 2 := rfl

theorem halfBHSBias_def : halfBHSBias = fun _ : ℕ → Bool ↦ (1 / 2 : ℝ) := rfl

private lemma bhsTransitionFun_emptyRule (z : ℕ → BHSAlphabet) :
    bhsTransitionFun emptyBHSRuleS halfBHSBias z = (1 / 4 : ℝ) := by
  simp [bhsTransitionFun_def, emptyBHSRuleS_def]

private lemma isProbabilityMeasure_bhsUniformLetter :
    IsProbabilityMeasure ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ]
  have hcard : (ENat.card BHSAlphabet : ℝ≥0∞) = 4 := by
    rw [ENat.card_prod]
    norm_num
  rw [hcard, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Uniform fair product measure `(1 / 4)^ℕ` on `ℕ → BHSAlphabet`. -/
@[expose] noncomputable def bhsFairProductMeasure : Measure (ℕ → BHSAlphabet) :=
  Measure.infinitePi (fun _ : ℕ ↦ ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet)))

theorem bhsFairProductMeasure_def :
    bhsFairProductMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet))) :=
  rfl

instance isProbabilityMeasure_bhsFairProductMeasure :
    IsProbabilityMeasure bhsFairProductMeasure := by
  refine ⟨?_⟩
  rw [bhsFairProductMeasure_def]
  have h1 := @Measure.infinitePi_pi ℕ (fun _ ↦ BHSAlphabet) (fun _ ↦ inferInstance)
    (fun _ ↦ ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet)))
    (fun _ ↦ isProbabilityMeasure_bhsUniformLetter) ∅ (fun _ ↦ Set.univ)
    (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi))
  simpa using h1

/-- The empty selector `emptyBHSRuleS` with fair bias `halfBHSBias` defines a valid BHS rule. -/
theorem bhs_emptyRule_isBHSRule : IsBHSRule emptyBHSRuleS halfBHSBias := by
  refine ⟨fun _ ↦ Finset.notMem_empty 0, fun _ ↦ Or.inl rfl, ?_, ?_⟩
  · intro _
    unfold halfBHSBias
    exact ⟨le_rfl, by norm_num⟩
  · have heq : bhsTransitionFun emptyBHSRuleS halfBHSBias = fun _ ↦ (1 / 4 : ℝ) :=
      funext bhsTransitionFun_emptyRule
    rw [heq]
    exact continuous_const

/-- Base-case block decomposition for the empty selector `emptyBHSRuleS`. -/
theorem bhs_emptyRule_hasBHSBlockDecomposition :
    ∃ O C R, HasBHSBlockDecomposition emptyBHSRuleS O C R := by
  let O : ℕ → (ℤ → Bool) → Finset ℤ := fun k _ ↦ {-((k + 1 : ℕ) : ℤ)}
  let C : ℕ → (ℤ → Bool) → Finset ℤ := fun k _ ↦ {-((k + 1 : ℕ) : ℤ)}
  let R : ℕ → (ℤ → Bool) → ℤ := fun k _ ↦ (k : ℤ)
  refine ⟨O, C, R, ?_, ?_, fun _ ↦ measurable_const, ?_, ?_, ?_⟩
  · intro k s
    by_cases hs : O k (fun _ ↦ true) = s
    · have heq : {y : ℤ → Bool | O k y = s} = Set.univ := by
        ext y; simp [← hs, O]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {y : ℤ → Bool | O k y = s} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hs (h ▸ rfl)
      rw [heq]; exact MeasurableSet.empty
  · intro k s
    by_cases hs : C k (fun _ ↦ true) = s
    · have heq : {y : ℤ → Bool | C k y = s} = Set.univ := by
        ext y; simp [← hs, C]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {y : ℤ → Bool | C k y = s} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hs (h ▸ rfl)
      rw [heq]; exact MeasurableSet.empty
  · intro k y j₀ hj₀ _
    simp only [O, Finset.mem_singleton] at hj₀
    refine ⟨by simp [C], fun t ht ↦ ?_⟩
    simp only [C, Finset.mem_singleton] at ht
    omega
  · intro k y j₀ j _ _ _ _
    right
    intro t ht
    exfalso
    simp [bhsDependencySet_def, emptyBHSRuleS] at ht
  · intro N
    have hev : ∀ᶠ k : ℕ in atTop,
        bernoulliHomMeasure ℤ fairCoinParam
          {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y} =
        1 := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have heq :
          {y : ℤ → Bool | (O k y).Nonempty ∧ (∀ t ∈ O k y, t < -(N : ℤ)) ∧ (N : ℤ) ≤ R k y} =
          Set.univ := by
        ext y
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        refine ⟨⟨-((k + 1 : ℕ) : ℤ), by simp [O]⟩, fun t ht ↦ ?_, ?_⟩
        · simp only [O, Finset.mem_singleton] at ht; omega
        · dsimp only [R]; exact_mod_cast hk
      rw [heq, measure_univ]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Cylinder mass of `bhsFairProductMeasure` on finite-length prefixes `Fin n → BHSAlphabet`. -/
@[simp]
theorem bhsFairProductMeasure_prefixProj (n : ℕ) (p : Fin n → BHSAlphabet) :
    bhsFairProductMeasure {x | TauCeti.Probability.prefixProj BHSAlphabet n x = p} =
      (1 / 4 : ℝ≥0∞) ^ n := by
  let t : ℕ → Set BHSAlphabet := fun i ↦ if h : i < n then {p ⟨i, h⟩} else Set.univ
  have hset : {x : ℕ → BHSAlphabet | TauCeti.Probability.prefixProj BHSAlphabet n x = p} =
      (Finset.range n : Set ℕ).pi t := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff,
      TauCeti.Probability.prefixProj_apply]
    constructor
    · intro h i hi
      simpa [t, hi] using h ⟨i, hi⟩
    · intro h ⟨i, hi⟩
      simpa [t, hi] using h i hi
  rw [hset, bhsFairProductMeasure_def,
    @Measure.infinitePi_pi ℕ (fun _ ↦ BHSAlphabet) (fun _ ↦ inferInstance)
      (fun _ ↦ ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet)))
      (fun _ ↦ isProbabilityMeasure_bhsUniformLetter) (Finset.range n) t
      (fun i _ ↦ MeasurableSet.of_discrete)]
  have hprod : ∏ i ∈ Finset.range n,
      ((1 / 4 : ℝ≥0∞) • (Measure.count : Measure BHSAlphabet)) (t i) =
      ∏ _i ∈ Finset.range n, (1 / 4 : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    simp [t, hin]
  rw [hprod, Finset.prod_const, Finset.card_range]

private lemma dualTransferOp_emptyRule_prefixProj (ν : Measure (ℕ → BHSAlphabet))
    (n : ℕ) (p : Fin (n + 1) → BHSAlphabet) :
    dualTransferOp (bhsTransitionFun emptyBHSRuleS halfBHSBias)
        bhs_emptyRule_isBHSRule.isDoeblinFunction ν
        {x | TauCeti.Probability.prefixProj BHSAlphabet (n + 1) x = p} =
      (1 / 4 : ℝ≥0∞) * ν {x | TauCeti.Probability.prefixProj BHSAlphabet n x = Fin.tail p} := by
  let g₀ := bhsTransitionFun emptyBHSRuleS halfBHSBias
  let hg₀ := bhs_emptyRule_isBHSRule.isDoeblinFunction
  let E : Set (ℕ → BHSAlphabet) :=
    {x | TauCeti.Probability.prefixProj BHSAlphabet (n + 1) x = p}
  let E' : Set (ℕ → BHSAlphabet) :=
    {x | TauCeti.Probability.prefixProj BHSAlphabet n x = Fin.tail p}
  have hE_meas : MeasurableSet E :=
    (TauCeti.Probability.measurable_prefixProj (n + 1)) (measurableSet_singleton p)
  have hE'_meas : MeasurableSet E' :=
    (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton (Fin.tail p))
  change dualTransferOp g₀ hg₀ ν E = (1 / 4 : ℝ≥0∞) * ν E'
  rw [← lintegral_indicator_one hE_meas,
    lintegral_dualTransferOp g₀ hg₀ ν (measurable_one.indicator hE_meas)]
  have hpref_iff : ∀ (a : BHSAlphabet) (x : ℕ → BHSAlphabet),
      prependSymbol a x ∈ E ↔ a = p 0 ∧ x ∈ E' := by
    intro a x
    simp only [E, E', mem_ofPred_eq, funext_iff, TauCeti.Probability.prefixProj_apply]
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun i ↦ ?_⟩
      simpa [Fin.tail] using h i.succ
    · rintro ⟨ha, hx⟩
      refine Fin.cases ?_ (fun i ↦ ?_)
      · simpa using ha
      · simpa [Fin.tail] using hx i
  have hinner : ∀ x : ℕ → BHSAlphabet,
      (∑ a : BHSAlphabet, ENNReal.ofReal (g₀ (prependSymbol a x)) *
        E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) (prependSymbol a x)) =
      (1 / 4 : ℝ≥0∞) * E'.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) x := by
    intro x
    have hsum : ∑ a : BHSAlphabet, ENNReal.ofReal (g₀ (prependSymbol a x)) *
          E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) (prependSymbol a x) =
        ENNReal.ofReal (g₀ (prependSymbol (p 0) x)) *
          E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) (prependSymbol (p 0) x) := by
      refine Finset.sum_eq_single (p 0) (fun a _ ha ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hnot : prependSymbol a x ∉ E := fun hm ↦ ha ((hpref_iff a x).mp hm).1
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hsum]
    dsimp only [g₀]
    rw [bhsTransitionFun_emptyRule]
    have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hquarter]
    congr 1
    by_cases hx : x ∈ E'
    · have hm : prependSymbol (p 0) x ∈ E := (hpref_iff (p 0) x).mpr ⟨rfl, hx⟩
      simp [hm, hx]
    · have hm : prependSymbol (p 0) x ∉ E := fun h ↦ hx ((hpref_iff (p 0) x).mp h).2
      simp [hm, hx]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (measurable_one.indicator hE'_meas), lintegral_indicator_one hE'_meas]

/-- Unconditional base case: for the trivial BHS rule `(emptyBHSRuleS, halfBHSBias)`,
`bhsFairProductMeasure` is the unique `g`-chain and the unique Doeblin measure. -/
theorem bhs_emptyRule_unique_isGChain_and_doeblinMeasure :
    let g₀ := bhsTransitionFun emptyBHSRuleS halfBHSBias
    let hg₀ := bhs_emptyRule_isBHSRule.isDoeblinFunction
    IsDoeblinMeasure g₀ hg₀ bhsFairProductMeasure ∧
    (∀ μ : Measure (ℕ → BHSAlphabet), isGChain g₀ hg₀ μ ↔ μ = bhsFairProductMeasure) ∧
    (∀ μ : Measure (ℕ → BHSAlphabet), IsDoeblinMeasure g₀ hg₀ μ ↔ μ = bhsFairProductMeasure) := by
  intro g₀ hg₀
  have hdoeb_fair : IsDoeblinMeasure g₀ hg₀ bhsFairProductMeasure := by
    refine ⟨isProbabilityMeasure_bhsFairProductMeasure, ?_⟩
    by_contra hne
    obtain ⟨n, p, hp⟩ := exists_prefixProj_ne
      (μ₁ := dualTransferOp g₀ hg₀ bhsFairProductMeasure) (μ₂ := bhsFairProductMeasure)
      (by rw [measure_univ, measure_univ]) hne
    cases n with
    | zero =>
      have heq : {x : ℕ → BHSAlphabet | TauCeti.Probability.prefixProj BHSAlphabet 0 x = p} =
          Set.univ := by
        ext x; simp [funext_iff]
      rw [heq, measure_univ, measure_univ] at hp
      exact hp rfl
    | succ n =>
      rw [dualTransferOp_emptyRule_prefixProj, bhsFairProductMeasure_prefixProj,
        bhsFairProductMeasure_prefixProj, ← pow_succ'] at hp
      exact hp rfl
  have hiter : ∀ (n : ℕ) (ν : Measure (ℕ → BHSAlphabet)) [IsProbabilityMeasure ν]
      (p : Fin n → BHSAlphabet),
      ((dualTransferOp g₀ hg₀)^[n] ν)
        {x | TauCeti.Probability.prefixProj BHSAlphabet n x = p} = (1 / 4 : ℝ≥0∞) ^ n := by
    intro n
    induction n with
    | zero =>
      intro ν hν p
      have heq : {x : ℕ → BHSAlphabet | TauCeti.Probability.prefixProj BHSAlphabet 0 x = p} =
          Set.univ := by
        ext x; simp [funext_iff]
      rw [Function.iterate_zero_apply, heq, measure_univ, pow_zero]
    | succ n ih =>
      intro ν hν p
      rw [Function.iterate_succ_apply', dualTransferOp_emptyRule_prefixProj, ih ν (Fin.tail p),
        ← pow_succ']
  have hchain_iff : ∀ μ : Measure (ℕ → BHSAlphabet),
      isGChain g₀ hg₀ μ ↔ μ = bhsFairProductMeasure := by
    intro μ
    constructor
    · intro hμ
      have : IsProbabilityMeasure μ := hμ.1
      by_contra hne
      obtain ⟨n, p, hp⟩ := exists_prefixProj_ne (μ₁ := μ) (μ₂ := bhsFairProductMeasure)
        (by rw [measure_univ, measure_univ]) hne
      cases n with
      | zero =>
        have heq : {x : ℕ → BHSAlphabet | TauCeti.Probability.prefixProj BHSAlphabet 0 x = p} =
            Set.univ := by
          ext x; simp [funext_iff]
        rw [heq, measure_univ, measure_univ] at hp
        exact hp rfl
      | succ n =>
        have hage := (hμ.2 (n + 1) (Nat.le_add_left 1 n)).2
        have hmap_meas : Measurable ((TauCeti.Probability.shift BHSAlphabet)^[n + 1]) :=
          TauCeti.Probability.measurable_shift.iterate (n + 1)
        have hprob_map : IsProbabilityMeasure
            (μ.map ((TauCeti.Probability.shift BHSAlphabet)^[n + 1])) :=
          ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
        have hval := hiter (n + 1) (μ.map ((TauCeti.Probability.shift BHSAlphabet)^[n + 1])) p
        rw [hage] at hval
        rw [hval, bhsFairProductMeasure_prefixProj] at hp
        exact hp rfl
    · rintro rfl
      exact hdoeb_fair.isGChain
  refine ⟨hdoeb_fair, hchain_iff, fun μ ↦ ⟨fun hμ ↦ (hchain_iff μ).mp hμ.isGChain, ?_⟩⟩
  rintro rfl
  exact hdoeb_fair

/-- Non-regular continuous finite-range Doeblin function `x ↦ 1_{x_0 = x_1}` on `ℕ → Bool`. -/
@[expose] def nonregularBoolDoeblin (x : ℕ → Bool) : ℝ :=
  if x 0 = x 1 then 1 else 0

/-- Definitional evaluation of `nonregularBoolDoeblin`. -/
@[simp]
theorem nonregularBoolDoeblin_apply (x : ℕ → Bool) :
    nonregularBoolDoeblin x = if x 0 = x 1 then 1 else 0 := rfl

theorem nonregularBoolDoeblin_def (x : ℕ → Bool) :
    nonregularBoolDoeblin x = if x 0 = x 1 then 1 else 0 := rfl

/-- `nonregularBoolDoeblin` is a continuous Doeblin function on `ℕ → Bool`. -/
theorem isDoeblinFunction_nonregularBoolDoeblin :
    IsDoeblinFunction nonregularBoolDoeblin := by
  refine ⟨?_, fun x ↦ by dsimp [nonregularBoolDoeblin]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  · have hpair : Continuous (fun x : ℕ → Bool ↦ (x 0, x 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    have hf : Continuous (fun p : Bool × Bool ↦ if p.1 = p.2 then (1 : ℝ) else 0) :=
      continuous_of_discreteTopology
    exact hf.comp hpair
  · rw [Fintype.sum_bool]
    cases h0 : x 0 <;> simp [nonregularBoolDoeblin, h0]

private lemma isDoeblinMeasure_dirac_const_nonregularBool (b : Bool) :
    IsDoeblinMeasure nonregularBoolDoeblin isDoeblinFunction_nonregularBoolDoeblin
      (Measure.dirac (fun _ : ℕ ↦ b)) := by
  refine ⟨inferInstance, ?_⟩
  let g := nonregularBoolDoeblin
  let hg := isDoeblinFunction_nonregularBoolDoeblin
  let x₀ : ℕ → Bool := fun _ ↦ b
  change dualTransferOp g hg (Measure.dirac x₀) = Measure.dirac x₀
  rw [dualTransferOp_def, Measure.dirac_bind (transferKernel g hg).measurable, transferKernel_apply]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_bool]
  have hpre_eq : prependSymbol b x₀ = x₀ := by
    ext n; cases n <;> rfl
  cases b
  · have htr : g (prependSymbol true x₀) = 0 := by simp [g, x₀]
    have hfl : g (prependSymbol false x₀) = 1 := by simp [g, x₀]
    rw [htr, hfl, hpre_eq]
    simp
  · have htr : g (prependSymbol true x₀) = 1 := by simp [g, x₀]
    have hfl : g (prependSymbol false x₀) = 0 := by simp [g, x₀]
    rw [htr, hfl, hpre_eq]
    simp

private lemma ergodic_dirac_const_shift (b : Bool) :
    Ergodic (TauCeti.Probability.shift Bool) (Measure.dirac (fun _ : ℕ ↦ b)) := by
  let x₀ : ℕ → Bool := fun _ ↦ b
  have hfix : TauCeti.Probability.shift Bool x₀ = x₀ := rfl
  have hmp :
      MeasurePreserving (TauCeti.Probability.shift Bool) (Measure.dirac x₀) (Measure.dirac x₀) :=
    ⟨TauCeti.Probability.measurable_shift, by
      rw [Measure.map_dirac' TauCeti.Probability.measurable_shift, hfix]⟩
  refine Ergodic.of_preimage_eq hmp fun s hs _ ↦ ?_
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hx : x₀ ∈ s
  · exact Or.inl ((mem_ae_dirac_iff hs).mpr hx)
  · exact Or.inr ((mem_ae_dirac_iff hs.compl).mpr hx)

/-- Hypothesis sharpness for regularity: dropping strict positivity (`IsRegularDoeblinFunction`)
yields a finite-range continuous Doeblin function `nonregularBoolDoeblin` on `ℕ → Bool`
(`variation n = 0` for `n ≥ 2`) possessing two distinct ergodic Doeblin measures. -/
theorem bool_nonregular_two_ergodic_doeblinMeasures :
    let hg := isDoeblinFunction_nonregularBoolDoeblin
    ¬ IsRegularDoeblinFunction nonregularBoolDoeblin ∧
    (∀ n : ℕ, 2 ≤ n → variation n nonregularBoolDoeblin = 0) ∧
    ∃ μ₁ μ₂ : Measure (ℕ → Bool),
      IsDoeblinMeasure nonregularBoolDoeblin hg μ₁ ∧
      IsDoeblinMeasure nonregularBoolDoeblin hg μ₂ ∧
      Ergodic (TauCeti.Probability.shift Bool) μ₁ ∧
      Ergodic (TauCeti.Probability.shift Bool) μ₂ ∧
      μ₁ ≠ μ₂ := by
  intro hg
  refine ⟨?_, ?_, Measure.dirac (fun _ ↦ true), Measure.dirac (fun _ ↦ false),
    isDoeblinMeasure_dirac_const_nonregularBool true,
    isDoeblinMeasure_dirac_const_nonregularBool false,
    ergodic_dirac_const_shift true, ergodic_dirac_const_shift false, ?_⟩
  · rintro ⟨_, hpos⟩
    have h0 := hpos fun n : ℕ ↦ decide (n = 0)
    simp at h0
  · intro n hn
    apply le_antisymm
    · refine csSup_le ⟨0, fun _ ↦ true, fun _ ↦ true, by simp, by simp⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      have h2 : ((2 : ℕ) : ℕ∞) ≤ agreementLength x y := (Nat.cast_le.mpr hn).trans hxy
      have hpref := coe_le_agreementLength_iff.mp h2
      have h0 : x 0 = y 0 := congrFun hpref ⟨0, by norm_num⟩
      have h1 : x 1 = y 1 := congrFun hpref ⟨1, by norm_num⟩
      have hgx : nonregularBoolDoeblin x = nonregularBoolDoeblin y := by simp [h0, h1]
      rw [hgx, sub_self, abs_zero]
    · exact variation_nonneg hg.continuous n
  · intro heq
    have h1 := congrArg (fun ν : Measure (ℕ → Bool) ↦ ν {x | x 0 = true}) heq
    have hmeas : MeasurableSet {x : ℕ → Bool | x 0 = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply 0)
    simp only [Measure.dirac_apply' _ hmeas, mem_ofPred_eq, Pi.one_apply, Bool.false_eq_true,
      indicator_of_mem, indicator_of_notMem, not_false_eq_true] at h1
    exact one_ne_zero h1

end BHSBaseAndSharpness

/-! ### Berger–Hoffman–Sidoravicius $\ell^{2+\epsilon}$ Non-Uniqueness Theorem -/

section BHSNonuniqueness

/-- **Berger–Hoffman–Sidoravicius (2018) $\ell^{2+\epsilon}$ Non-Uniqueness Theorem**:
for every $\epsilon > 0$, there exists a valid BHS rule `(S, ξ)` on `BHSAlphabet := Bool × Bool`
with $\sum_{n=0}^{\infty} \mathrm{var}_n(g_{S,\xi})^{2+\epsilon} < \infty$, an ergodic Doeblin
measure `νPos`, a BHS hierarchical block decomposition `(O, C, R)`, and a BHS tail signature `X`
concentrated at `+1` under `νPos` (`N. Berger, C. Hoffman, V. Sidoravicius (2018), Ergodic Theory
Dynam. Systems 38(4), 1342–1352, Theorem 1 & Lemma 7`). -/
theorem bhs_l2_plus_eps_nonuniqueness (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ) (hrule : IsBHSRule S ξ)
      (νPos : Measure (ℕ → BHSAlphabet)) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
      (R : ℕ → (ℤ → Bool) → ℤ) (X : (ℕ → BHSAlphabet) → ℤ),
      Summable (fun n : ℕ ↦ variation n (bhsTransitionFun S ξ) ^ (2 + ε)) ∧
      IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νPos ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νPos ∧
      HasBHSBlockDecomposition S O C R ∧
      IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X ∧
      νPos {w | X w = 1} = 1 := by
  let P : ℕ := PaperLib.SymbolicDynamics.FullShift.bhsParamOfEps ε
  have hP32 : 32 ≤ P := PaperLib.SymbolicDynamics.FullShift.bhsParamOfEps_ge ε
  have hP3 : 3 ≤ P := by omega
  let hrule : IsBHSRule (bhsRuleS P) (bhsRuleXi P) := isBHSRule_bhsRule hP3
  let g : (ℕ → BHSAlphabet) → ℝ := bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)
  let hg : IsDoeblinFunction g := hrule.isDoeblinFunction
  have hsum : Summable (fun n : ℕ ↦ variation n g ^ (2 + ε)) :=
    summable_variation_bhsTransitionFun hε
  have hblk : HasBHSBlockDecomposition (bhsRuleS P) (bhsO P) (bhsC P) (bhsR P) :=
    hasBHSBlockDecomposition_bhsRule hP32
  have hshift : ∀ m : ℕ, ∑' k : ℕ,
      ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ))} ≠ ⊤ := by
    intro m
    refine ne_top_of_le_ne_top (tsum_not_bhsO_lt_ne_top hP32 m) ?_
    refine tsum_le_tsum fun k ↦ measure_mono ?_
    intro y hy hgood
    exact hy ⟨hgood.1, hgood.2.1⟩
  have hsig : IsBHSTailSignature g hg (bhsC P) (bhsTailSignature P) :=
    isBHSTailSignature_bhsRule hP32 (tsum_not_bhsNested_ne_top hP32) hshift
  obtain ⟨μ, hμ_doeb, hμ_erg⟩ := exists_ergodic_isDoeblinMeasure g hg
  have : IsProbabilityMeasure μ := hμ_doeb.1
  let A : Set (ℕ → BHSAlphabet) := {w | bhsTailSignature P w = 1}
  have hA_meas : MeasurableSet A := hsig.1 (measurableSet_singleton 1)
  have hA_pre : TauCeti.Probability.shift BHSAlphabet ⁻¹' A = A := by
    ext w; simp only [A, mem_preimage, mem_ofPred_eq, hsig.2.1 w]
  have hA_01 : μ A = 0 ∨ μ Aᶜ = 0 :=
    (hμ_erg.ae_empty_or_univ hA_meas.nullMeasurableSet (by rw [hA_pre])).imp
      ae_eq_empty.mp ae_eq_univ.mp
  rcases hA_01 with hzero | hcompl
  · have hae_pm : ∀ᵐ w ∂μ, bhsTailSignature P w = 1 ∨ bhsTailSignature P w = -1 :=
      (hsig.2.2.2 μ hμ_doeb.isGChain).1
    have hneg_compl_zero : μ {w : ℕ → BHSAlphabet | bhsTailSignature P w = -1}ᶜ = 0 := by
      have hsub : {w : ℕ → BHSAlphabet | bhsTailSignature P w = -1}ᶜ ⊆
          A ∪ {w : ℕ → BHSAlphabet |
            ¬ (bhsTailSignature P w = 1 ∨ bhsTailSignature P w = -1)} := by
        intro w hw
        by_cases h1 : bhsTailSignature P w = 1
        · exact Or.inl h1
        · exact Or.inr fun hpm ↦ hw (hpm.resolve_left h1)
      exact measure_mono_null hsub (measure_union_null hzero (ae_iff.mp hae_pm))
    have hneg_meas : MeasurableSet {w : ℕ → BHSAlphabet | bhsTailSignature P w = -1} :=
      hsig.1 (measurableSet_singleton (-1))
    have hneg_one : μ {w : ℕ → BHSAlphabet | bhsTailSignature P w = -1} = 1 := by
      have hadd := measure_add_measure_compl (μ := μ) hneg_meas
      rw [measure_univ, hneg_compl_zero, add_zero] at hadd
      exact hadd
    have hpos_conj : (μ.map bhsInvM) A = 1 := by
      rw [Measure.map_apply measurable_bhsInvM hA_meas]
      have hpre : bhsInvM ⁻¹' A = {w : ℕ → BHSAlphabet | bhsTailSignature P w = -1} := by
        ext w; simp only [A, mem_preimage, mem_ofPred_eq, hsig.2.2.1 w]; omega
      rw [hpre, hneg_one]
    exact ⟨bhsRuleS P, bhsRuleXi P, hrule, μ.map bhsInvM, bhsO P, bhsC P, bhsR P,
      bhsTailSignature P, hsum, bhs_conj_map_bhsInvM_isDoeblinMeasure hrule hμ_doeb,
      bhs_conj_map_bhsInvM_ergodic hμ_erg, hblk, hsig, hpos_conj⟩
  · have hpos_one : μ A = 1 := by
      have hadd := measure_add_measure_compl (μ := μ) hA_meas
      rw [measure_univ, hcompl, add_zero] at hadd
      exact hadd
    exact ⟨bhsRuleS P, bhsRuleXi P, hrule, μ, bhsO P, bhsC P, bhsR P, bhsTailSignature P,
      hsum, hμ_doeb, hμ_erg, hblk, hsig, hpos_one⟩

/-- Complete two-measure BHS block-tail witness produced by `bhs_l2_plus_eps_nonuniqueness`
together with the conjugate measure `νNeg := νPos.map bhsInvM`. -/
theorem bhs_exists_block_tail_witness (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : (ℕ → Bool) → Finset ℕ) (ξ : (ℕ → Bool) → ℝ) (hrule : IsBHSRule S ξ)
      (νPos νNeg : Measure (ℕ → BHSAlphabet)) (O C : ℕ → (ℤ → Bool) → Finset ℤ)
      (R : ℕ → (ℤ → Bool) → ℤ) (X : (ℕ → BHSAlphabet) → ℤ),
      Summable (fun n : ℕ ↦ variation n (bhsTransitionFun S ξ) ^ (2 + ε)) ∧
      IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νPos ∧
      IsDoeblinMeasure (bhsTransitionFun S ξ) hrule.isDoeblinFunction νNeg ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νPos ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νNeg ∧
      νNeg = νPos.map bhsInvM ∧
      HasBHSBlockDecomposition S O C R ∧
      IsBHSTailSignature (bhsTransitionFun S ξ) hrule.isDoeblinFunction C X ∧
      νPos {w | X w = 1} = 1 ∧
      νNeg {w | X w = -1} = 1 ∧
      νPos ≠ νNeg := by
  obtain ⟨S, ξ, hrule, νPos, O, C, R, X, hsum, hdoebPos, hErgPos, hblk, hsig, hpos⟩ :=
    bhs_l2_plus_eps_nonuniqueness ε hε
  have : IsProbabilityMeasure νPos := hdoebPos.1
  obtain ⟨hneg, hne⟩ := bhs_conj_map_bhsInvM_ne_of_tailSignature hsig hpos
  exact ⟨S, ξ, hrule, νPos, νPos.map bhsInvM, O, C, R, X, hsum, hdoebPos,
    bhs_conj_map_bhsInvM_isDoeblinMeasure hrule hdoebPos, hErgPos,
    bhs_conj_map_bhsInvM_ergodic hErgPos, rfl, hblk, hsig, hpos, hneg, hne⟩

/-- Existence of an $M$-invariant regular Doeblin function `g` with $\ell^{2+\epsilon}$
variations and two distinct conjugate ergodic Doeblin measures `νPos ≠ νPos.map bhsInvM`. -/
theorem bhs_exists_l2_plus_eps_nonunique_doeblinFunction (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsRegularDoeblinFunction g)
      (νPos νNeg : Measure (ℕ → BHSAlphabet)),
      Summable (fun n : ℕ ↦ variation n g ^ (2 + ε)) ∧
      (∀ z : ℕ → BHSAlphabet, g (bhsInvM z) = g z) ∧
      IsDoeblinMeasure g hg.isDoeblinFunction νPos ∧
      IsDoeblinMeasure g hg.isDoeblinFunction νNeg ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νPos ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νNeg ∧
      νNeg = νPos.map bhsInvM ∧
      νPos ≠ νNeg := by
  obtain ⟨S, ξ, hrule, νPos, νNeg, _, _, _, _, hsum, hdoebPos, hdoebNeg, hErgPos, hErgNeg,
    hconj, _, _, _, _, hne⟩ := bhs_exists_block_tail_witness ε hε
  exact ⟨bhsTransitionFun S ξ, hrule.isRegularDoeblinFunction, νPos, νNeg, hsum,
    bhsTransitionFun_bhsInvM S ξ, hdoebPos, hdoebNeg, hErgPos, hErgNeg, hconj, hne⟩

/-- Concrete $\epsilon = 1$ specialization giving an $M$-invariant regular Doeblin function on
`ℕ → BHSAlphabet` with two distinct conjugate ergodic Doeblin measures. -/
theorem bhs_exists_two_ergodic_doeblinMeasures :
    ∃ (g : (ℕ → BHSAlphabet) → ℝ) (hg : IsRegularDoeblinFunction g)
      (νPos νNeg : Measure (ℕ → BHSAlphabet)),
      (∀ z : ℕ → BHSAlphabet, g (bhsInvM z) = g z) ∧
      IsDoeblinMeasure g hg.isDoeblinFunction νPos ∧
      IsDoeblinMeasure g hg.isDoeblinFunction νNeg ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νPos ∧
      Ergodic (TauCeti.Probability.shift BHSAlphabet) νNeg ∧
      νNeg = νPos.map bhsInvM ∧
      νPos ≠ νNeg := by
  obtain ⟨g, hg, νPos, νNeg, _, hgM, hdoebPos, hdoebNeg, hErgPos, hErgNeg, hconj, hne⟩ :=
    bhs_exists_l2_plus_eps_nonunique_doeblinFunction 1 zero_lt_one
  exact ⟨g, hg, νPos, νNeg, hgM, hdoebPos, hdoebNeg, hErgPos, hErgNeg, hconj, hne⟩

end BHSNonuniqueness

end SymbolicDynamics.FullShift
