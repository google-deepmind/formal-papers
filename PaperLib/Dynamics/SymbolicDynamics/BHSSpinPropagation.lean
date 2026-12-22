module

public import PaperLib.Dynamics.SymbolicDynamics.BHSBlocks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berger–Hoffman–Sidoravicius Spin Majority Propagation and Tail Signatures

This module establishes the probabilistic spin-propagation estimates and shift-invariant tail
signature for Berger–Hoffman–Sidoravicius (BHS) `g`-chains on the four-letter full shift
`BHSAlphabet = Bool × Bool`:

* **Fair-coin `y`-marginals**: for any valid BHS rule `(S, ξ)` and any `g`-chain `μ`, the first
  (`y`) coordinate marginal of `μ` on `ℕ → Bool` and of its canonical two-sided extension
  `twoSidedGChainLaw` on `ℤ → Bool` are both fair i.i.d. Bernoulli product measures
  (`map_fst_eq_bernoulliHomMeasure_nat`, `map_fst_twoSidedGChainLaw_eq_bernoulliHomMeasure`).
* **Exponential MGF majority propagation**: the elementary step bound `bhs_mgf_step_le` and the
  backward transfer-operator martingale bound `twoSidedGChainLaw_bhsNested_majoritySign_ne_le`,
  showing that across nested openings `bhsC P k` and `bhsC P (k + 1)` the majority signs disagree
  with probability at most `exp(-m_{k+1} * α_{k+2}^2)`.
* **Shift-invariant tail signature**: the opening majority observable `bhsOpenSignAt` and the
  asymptotic tail signature `bhsTailSignature`, proved to satisfy `IsBHSTailSignature` under the
  BHS hierarchical rule (`isBHSTailSignature_bhsRule`).

All definitions and theorems are proved under standard Lean axioms only.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.SymbolicDynamics.FullShift
open scoped ENNReal BigOperators Topology

namespace SymbolicDynamics.FullShift

/-! ### Fair-Coin `y`-Marginals of BHS `g`-Chains -/

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

private lemma measurable_proj_fst (ι : Type*) :
    Measurable (fun w : ι → BHSAlphabet ↦ fun i : ι ↦ (w i).1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

private lemma bernoulliHomMeasure_fairCoin_cyl {ι : Type*} (F : Finset ι) (q : F → Bool) :
    ProbabilityTheory.bernoulliHomMeasure ι fairCoinParam
        {y : ι → Bool | ∀ i : F, y i.val = q i} =
      (1 / 2 : ℝ≥0∞) ^ F.card := by
  let S : Set ι := (F : Set ι)
  let qS : S → Bool := fun i ↦ q ⟨i.val, Finset.mem_coe.mp i.property⟩
  have hpre : {y : ι → Bool | ∀ i : F, y i.val = q i} =
      S.domRestrict ⁻¹' ({qS} : Set (S → Bool)) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff, Set.domRestrict_apply,
      qS]
    exact ⟨fun h ⟨x, hx⟩ ↦ h ⟨x, Finset.mem_coe.mp hx⟩,
      fun h ⟨x, hx⟩ ↦ h ⟨x, Finset.mem_coe.mpr hx⟩⟩
  have hmeas_dom : Measurable (S.domRestrict : (ι → Bool) → S → Bool) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [hpre, ProbabilityTheory.bernoulliHomMeasure_def,
    ← Measure.map_apply hmeas_dom (measurableSet_singleton qS),
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure,
    ProbabilityTheory.bernoulliProdMeasure_singleton]
  have hval : ∀ b : Bool,
      (if b then (unitInterval.toNNReal fairCoinParam : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm fairCoinParam) : ℝ≥0∞)) =
        (1 / 2 : ℝ≥0∞) := fun b ↦ by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
        fairCoinParam_coe]
      norm_num [ofReal_half]
    · simp only [↓reduceIte]
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, fairCoinParam_coe, ofReal_half]
  simp_rw [hval, Finset.prod_const, Finset.card_univ]
  congr 1
  convert Fintype.card_ofFinset F fun _ ↦ Finset.mem_coe

private lemma bernoulliHomMeasure_fairCoin_prefix (n : ℕ) (p : Fin n → Bool) :
    ProbabilityTheory.bernoulliHomMeasure ℕ fairCoinParam
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  let q : Finset.range n → Bool := fun i ↦ p ⟨i.val, Finset.mem_range.mp i.property⟩
  have hset : {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} =
      {y : ℕ → Bool | ∀ i : Finset.range n, y i.val = q i} := by
    ext y
    simp only [mem_ofPred_eq, funext_iff, TauCeti.Probability.prefixProj_apply]
    exact ⟨fun h ⟨i, hi⟩ ↦ h ⟨i, Finset.mem_range.mp hi⟩,
      fun h ⟨i, hi⟩ ↦ h ⟨i, Finset.mem_range.mpr hi⟩⟩
  rw [hset, bernoulliHomMeasure_fairCoin_cyl (Finset.range n) q, Finset.card_range]

private lemma dualTransferOp_iterate_y_prefix {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (ν : Measure (ℕ → BHSAlphabet)) [IsProbabilityMeasure ν]
    (n : ℕ) (p : Fin n → Bool) :
    ((dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction)^[n] ν)
        {w : ℕ → BHSAlphabet |
          TauCeti.Probability.prefixProj Bool n (fun i ↦ (w i).1) = p} =
      (1 / 2 : ℝ≥0∞) ^ n := by
  induction n with
  | zero =>
    have huniv : {w : ℕ → BHSAlphabet |
        TauCeti.Probability.prefixProj Bool 0 (fun i ↦ (w i).1) = p} = Set.univ := by
      ext w; simp [funext_iff]
    rw [Function.iterate_zero_apply, huniv, measure_univ, pow_zero]
  | succ n ih =>
    let E : Set (ℕ → BHSAlphabet) :=
      {w | TauCeti.Probability.prefixProj Bool (n + 1) (fun i ↦ (w i).1) = p}
    let E' : Set (ℕ → BHSAlphabet) :=
      {w | TauCeti.Probability.prefixProj Bool n (fun i ↦ (w i).1) = Fin.tail p}
    have hE : MeasurableSet E :=
      ((TauCeti.Probability.measurable_prefixProj (n + 1)).comp (measurable_proj_fst ℕ))
        (measurableSet_singleton p)
    have hE' : MeasurableSet E' :=
      ((TauCeti.Probability.measurable_prefixProj n).comp (measurable_proj_fst ℕ))
        (measurableSet_singleton (Fin.tail p))
    have hmeas_ind : Measurable (E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞)) :=
      measurable_const.indicator hE
    have hmeas_ind' : Measurable (E'.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞)) :=
      measurable_const.indicator hE'
    change ((dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction)^[n + 1] ν) E = _
    rw [Function.iterate_succ_apply', ← lintegral_indicator_one hE,
      lintegral_dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction _ hmeas_ind]
    have hstep : ∀ w : ℕ → BHSAlphabet,
        ∑ a : BHSAlphabet,
            ENNReal.ofReal (bhsTransitionFun S ξ (prependSymbol a w)) *
              E.indicator 1 (prependSymbol a w) =
          (1 / 2 : ℝ≥0∞) * E'.indicator 1 w := fun w ↦ by
      rw [Fintype.sum_prod_type]
      have hmem : ∀ (y₀ x₀ : Bool), prependSymbol (y₀, x₀) w ∈ E ↔ y₀ = p 0 ∧ w ∈ E' := by
        intro y₀ x₀
        simp only [E, E', mem_ofPred_eq, funext_iff, TauCeti.Probability.prefixProj_apply]
        exact ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa [Fin.tail] using h i.succ⟩,
          fun ⟨hy, hw⟩ i ↦ Fin.cases (by simpa using hy) (fun j ↦ by simpa [Fin.tail] using hw j) i⟩
      have hinner : ∀ y₀ : Bool,
          (∑ x₀ : Bool,
            ENNReal.ofReal (bhsTransitionFun S ξ (prependSymbol (y₀, x₀) w)) *
              E.indicator 1 (prependSymbol (y₀, x₀) w)) =
            if y₀ = p 0 then (1 / 2 : ℝ≥0∞) * E'.indicator 1 w else 0 := fun y₀ ↦ by
        by_cases hy : y₀ = p 0
        · subst hy
          have hterm : ∀ x₀ : Bool,
              E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) (prependSymbol (p 0, x₀) w) =
                E'.indicator 1 w := fun x₀ ↦ by
            by_cases hw : w ∈ E'
            · simp [Set.indicator_of_mem ((hmem (p 0) x₀).mpr ⟨rfl, hw⟩), Set.indicator_of_mem hw]
            · simp [Set.indicator_of_notMem (fun h ↦ hw ((hmem (p 0) x₀).mp h).2),
                Set.indicator_of_notMem hw]
          simp_rw [hterm, ← Finset.sum_mul,
            ← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ ↦ hrule.isDoeblinFunction.nonneg _),
            bhsTransitionFun_sum_x hrule.1 ξ w (p 0), ofReal_half]
          simp only [ite_true]
        · have hzero : ∀ x₀ : Bool,
              E.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞) (prependSymbol (y₀, x₀) w) = 0 :=
            fun x₀ ↦ Set.indicator_of_notMem (fun h ↦ hy ((hmem y₀ x₀).mp h).1) _
          simp only [hzero, mul_zero, Finset.sum_const_zero, hy, ite_false]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hstep]
    rw [lintegral_const_mul _ hmeas_ind', lintegral_indicator_one hE', ih (Fin.tail p), pow_succ']

/-- For any BHS rule `(S, ξ)` and any `g`-chain `μ`, the first-coordinate (`y`) marginal of `μ` on
`ℕ → Bool` is the fair i.i.d. Bernoulli product measure. -/
theorem map_fst_eq_bernoulliHomMeasure_nat {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) :
    μ.map (fun w i ↦ (w i).1) = ProbabilityTheory.bernoulliHomMeasure ℕ fairCoinParam := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure (μ.map (fun w i ↦ (w i).1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_proj_fst ℕ).aemeasurable).mpr hμ.1
  by_contra hne
  obtain ⟨n, p, hdiff⟩ := exists_prefixProj_ne (by simp) hne
  apply hdiff
  have hmeas_cyl : MeasurableSet
      {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool n y = p} :=
    (TauCeti.Probability.measurable_prefixProj n) (measurableSet_singleton p)
  rw [Measure.map_apply (measurable_proj_fst ℕ) hmeas_cyl, bernoulliHomMeasure_fairCoin_prefix]
  cases n with
  | zero =>
    have huniv : ((fun w : ℕ → BHSAlphabet ↦ fun i ↦ (w i).1) ⁻¹'
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool 0 y = p}) = Set.univ := by
      ext w; simp [funext_iff]
    rw [huniv, measure_univ, pow_zero]
  | succ m =>
    have hage := (hμ.2 (m + 1) (Nat.succ_pos m)).2
    have : IsProbabilityMeasure (μ.map ((TauCeti.Probability.shift BHSAlphabet)^[m + 1])) :=
      (Measure.isProbabilityMeasure_map_iff
        ((TauCeti.Probability.measurable_shift (α := BHSAlphabet)).iterate (m + 1)).aemeasurable
        ).mpr hμ.1
    rw [← hage]
    exact dualTransferOp_iterate_y_prefix hrule _ (m + 1) p

private lemma transferKernel_fst_zero_eq_half {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (x : ℕ → BHSAlphabet) (y₀ : Bool) :
    transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction x
        {w : ℕ → BHSAlphabet | (w 0).1 = y₀} = (1 / 2 : ℝ≥0∞) := by
  let Q : Set (ℕ → BHSAlphabet) := {w | (w 0).1 = y₀}
  have hQ : MeasurableSet Q :=
    (measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton y₀)
  change transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction x Q = _
  rw [transferKernel_apply, Measure.sum_apply _ hQ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hQ]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y' : Bool,
      (∑ x₀ : Bool, ENNReal.ofReal (bhsTransitionFun S ξ (prependSymbol (y', x₀) x)) *
          Q.indicator 1 (prependSymbol (y', x₀) x)) =
        if y' = y₀ then (1 / 2 : ℝ≥0∞) else 0 := fun y' ↦ by
    by_cases hy : y' = y₀
    · subst hy
      have hind : ∀ x₀ : Bool, Q.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞)
          (prependSymbol (y', x₀) x) = 1 := fun x₀ ↦ Set.indicator_of_mem rfl _
      simp_rw [hind, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ ↦ hrule.isDoeblinFunction.nonneg _),
        bhsTransitionFun_sum_x hrule.1 ξ x y', ofReal_half, ite_true]
    · have hind : ∀ x₀ : Bool, Q.indicator (1 : (ℕ → BHSAlphabet) → ℝ≥0∞)
          (prependSymbol (y', x₀) x) = 0 := fun x₀ ↦
        Set.indicator_of_notMem (by simpa [Q] using hy) _
      simp only [hind, mul_zero, Finset.sum_const_zero, hy, ite_false]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma twoSidedGChainLaw_fst_Icc {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ)
    (a b : ℕ) (q : Finset.Icc (-(a : ℤ)) (b : ℤ) → Bool) :
    twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ
        {z : ℤ → BHSAlphabet | ∀ i : Finset.Icc (-(a : ℤ)) (b : ℤ), (z i.val).1 = q i} =
      (1 / 2 : ℝ≥0∞) ^ (a + b + 1) := by
  have : IsProbabilityMeasure μ := hμ.1
  induction b with
  | zero =>
    let p : Fin (a + 1) → Bool := fun i ↦
      q ⟨-(i.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hpre : {z : ℤ → BHSAlphabet |
          ∀ i : Finset.Icc (-(a : ℤ)) ((0 : ℕ) : ℤ), (z i.val).1 = q i} =
        twoSidedBackwardProj ⁻¹'
          {w : ℕ → BHSAlphabet |
            TauCeti.Probability.prefixProj Bool (a + 1) (fun i ↦ (w i).1) = p} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage, funext_iff, TauCeti.Probability.prefixProj_apply,
        twoSidedBackwardProj_apply, p]
      refine ⟨fun h i ↦ h ⟨-(i.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        fun h ⟨t, ht⟩ ↦ ?_⟩
      rw [Finset.mem_Icc] at ht
      have hi := h ⟨(-t).toNat, by omega⟩
      have ht_eq : -(((-t).toNat : ℕ) : ℤ) = t := by omega
      simpa only [ht_eq] using hi
    have hmeas_p : MeasurableSet
        {w : ℕ → BHSAlphabet |
          TauCeti.Probability.prefixProj Bool (a + 1) (fun i ↦ (w i).1) = p} :=
      ((TauCeti.Probability.measurable_prefixProj (a + 1)).comp (measurable_proj_fst ℕ))
        (measurableSet_singleton p)
    have hmeas_y : MeasurableSet
        {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool (a + 1) y = p} :=
      (TauCeti.Probability.measurable_prefixProj (a + 1)) (measurableSet_singleton p)
    rw [hpre, ← Measure.map_apply measurable_twoSidedBackwardProj hmeas_p,
      map_twoSidedBackwardProj_twoSidedGChainLaw]
    change μ ((fun w i ↦ (w i).1) ⁻¹'
      {y : ℕ → Bool | TauCeti.Probability.prefixProj Bool (a + 1) y = p}) = _
    rw [← Measure.map_apply (measurable_proj_fst ℕ) hmeas_y,
      map_fst_eq_bernoulliHomMeasure_nat hrule hμ, bernoulliHomMeasure_fairCoin_prefix, add_zero]
  | succ b ih =>
    let q' : Finset.Icc (-(a : ℤ)) (b : ℤ) → Bool := fun i ↦
      q ⟨i.val, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp i.property).1, by have := (Finset.mem_Icc.mp i.property).2; omega⟩⟩
    let y₀ : Bool := q ⟨((b + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    let P_b : Set (Fin (b + 1) → (ℕ → BHSAlphabet)) :=
      {u | (∀ d : Fin (a + 1), (u 0 d.val).1 =
              q' ⟨-(d.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ∧
            ∀ k : Fin b, (u k.succ 0).1 =
              q' ⟨(k.val + 1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩}
    let Q_b : Set (ℕ → BHSAlphabet) := {w | (w 0).1 = y₀}
    have hP_b : MeasurableSet P_b := by
      have h1 : MeasurableSet {u : Fin (b + 1) → (ℕ → BHSAlphabet) | ∀ d : Fin (a + 1),
          (u 0 d.val).1 = q' ⟨-(d.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun d ↦
          (measurable_fst.comp ((measurable_pi_apply d.val).comp (measurable_pi_apply 0)))
            (measurableSet_singleton _)
      have h2 : MeasurableSet {u : Fin (b + 1) → (ℕ → BHSAlphabet) | ∀ k : Fin b,
          (u k.succ 0).1 = q' ⟨(k.val + 1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun k ↦
          (measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_pi_apply k.succ)))
            (measurableSet_singleton _)
      exact h1.inter h2
    have hQ_b : MeasurableSet Q_b :=
      (measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton y₀)
    have hmeas_cyl : ∀ (m : ℕ) (r : Finset.Icc (-(a : ℤ)) (m : ℤ) → Bool),
        MeasurableSet {z : ℤ → BHSAlphabet |
          ∀ i : Finset.Icc (-(a : ℤ)) (m : ℤ), (z i.val).1 = r i} := fun m r ↦ by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        (measurable_fst.comp (measurable_pi_apply i.val)) (measurableSet_singleton (r i))
    have hpre_b : twoSidedPath ⁻¹'
        {z : ℤ → BHSAlphabet | ∀ i : Finset.Icc (-(a : ℤ)) (b : ℤ), (z i.val).1 = q' i} =
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ fun i : Fin (b + 1) ↦ ω i.val) ⁻¹' P_b := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, P_b]
      have h0eq : twoSidedPath ω 0 = ω 0 0 := twoSidedPath_ofNat ω 0
      constructor
      · intro h
        refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun k ↦ ?_⟩
        · cases d with
          | zero =>
            have h0 := h ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            rw [h0eq] at h0
            simpa [Fin.val_zero] using h0
          | succ m =>
            have hi := h ⟨Int.negSucc m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            rw [twoSidedPath_negSucc] at hi
            have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
            convert hi using 2
            · rfl
            · exact Subtype.ext hneg.symm
        · have hi := h ⟨((k.val + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          rw [twoSidedPath_ofNat] at hi
          simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi
      · rintro ⟨hneg, hpos⟩ ⟨t, ht⟩
        rw [Finset.mem_Icc] at ht
        cases t with
        | ofNat n =>
          cases n with
          | zero =>
            have h0 := hneg 0
            change (twoSidedPath ω 0).1 = _
            rw [h0eq]
            simpa [Fin.val_zero] using h0
          | succ k =>
            have hkb : k < b := by simp only [Int.ofNat_eq_natCast] at ht; omega
            have hk := hpos ⟨k, hkb⟩
            change (ω (k + 1) 0).1 = _
            convert hk using 2
            · rfl
            · exact Subtype.ext (by simp [Int.ofNat_eq_natCast])
        | negSucc m =>
          have hd := hneg ⟨m + 1, by omega⟩
          have heq : -((m + 1 : ℕ) : ℤ) = Int.negSucc m := by omega
          simpa only [Fin.val_zero, twoSidedPath_negSucc, heq] using hd
    have hpre_succ : twoSidedPath ⁻¹'
        {z : ℤ → BHSAlphabet |
          ∀ i : Finset.Icc (-(a : ℤ)) ((b + 1 : ℕ) : ℤ), (z i.val).1 = q i} =
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ ((fun i : Fin (b + 1) ↦ ω i.val), ω (b + 1))) ⁻¹'
          (P_b ×ˢ Q_b) := by
      ext ω
      simp only [mem_preimage, mem_prod, mem_ofPred_eq]
      constructor
      · intro h
        have h' : ω ∈ twoSidedPath ⁻¹' {z : ℤ → BHSAlphabet |
            ∀ i : Finset.Icc (-(a : ℤ)) (b : ℤ), (z i.val).1 = q' i} := fun i ↦
          h ⟨i.val, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp i.property).1, by have := (Finset.mem_Icc.mp i.property).2; omega⟩⟩
        rw [hpre_b] at h'
        refine ⟨h', ?_⟩
        have hb1 := h ⟨((b + 1 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        rw [twoSidedPath_ofNat] at hb1
        exact hb1
      · rintro ⟨hP, hQ⟩ ⟨t, ht⟩
        rw [Finset.mem_Icc] at ht
        by_cases htb : t ≤ (b : ℤ)
        · have hmem : ω ∈ (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ fun i : Fin (b + 1) ↦ ω i.val) ⁻¹'
            P_b := hP
          rw [← hpre_b] at hmem
          exact hmem ⟨t, Finset.mem_Icc.mpr ⟨ht.1, htb⟩⟩
        · have ht_eq : t = ((b + 1 : ℕ) : ℤ) := by omega
          subst ht_eq
          rw [twoSidedPath_ofNat]
          exact hQ
    have hmeas_pair : Measurable
        (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ ((fun i : Fin (b + 1) ↦ ω i.val), ω (b + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
        (measurable_pi_apply (b + 1))
    have hmeas_pref : Measurable (fun ω : ℕ → (ℕ → BHSAlphabet) ↦ fun i : Fin (b + 1) ↦ ω i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    rw [twoSidedGChainLaw_def, Measure.map_apply measurable_twoSidedPath (hmeas_cyl (b + 1) q),
      hpre_succ, ← Measure.map_apply hmeas_pair (hP_b.prod hQ_b),
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.compProd_apply_prod hP_b hQ_b]
    have hker : ∀ u : Fin (b + 1) → (ℕ → BHSAlphabet),
        ((transferKernel (bhsTransitionFun S ξ) hrule.isDoeblinFunction).comap
          (fun w : Fin (b + 1) → (ℕ → BHSAlphabet) ↦ w (Fin.last b))
          (measurable_pi_apply (Fin.last b))) u Q_b = (1 / 2 : ℝ≥0∞) := fun u ↦ by
      rw [ProbabilityTheory.Kernel.comap_apply]
      exact transferKernel_fst_zero_eq_half hrule (u (Fin.last b)) y₀
    simp_rw [hker]
    rw [setLIntegral_const, Measure.map_apply hmeas_pref hP_b, ← hpre_b,
      ← Measure.map_apply measurable_twoSidedPath (hmeas_cyl b q'), ← twoSidedGChainLaw_def,
      ih q', show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, pow_succ' (1 / 2 : ℝ≥0∞) (a + b + 1)]

/-- For any BHS rule `(S, ξ)` and any `g`-chain `μ`, the first-coordinate (`y`) marginal of the
two-sided extension `twoSidedGChainLaw` on `ℤ → Bool` is the fair i.i.d. Bernoulli product
measure. -/
theorem map_fst_twoSidedGChainLaw_eq_bernoulliHomMeasure {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ) :
    (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ).map
        (fun z i ↦ (z i).1) =
      ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam := by
  have : IsProbabilityMeasure μ := hμ.1
  let ν := twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ
  let C : Set (Set (ℤ → Bool)) :=
    {s | ∃ (a b : ℕ) (q : Finset.Icc (-(a : ℤ)) (b : ℤ) → Bool),
      s = {y : ℤ → Bool | ∀ i : Finset.Icc (-(a : ℤ)) (b : ℤ), y i.val = q i}}
  have hpi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, q₁, rfl⟩ _ ⟨a₂, b₂, q₂, rfl⟩ ⟨y₀, hy₁, hy₂⟩
    let a := max a₁ a₂; let b := max b₁ b₂
    refine ⟨a, b, fun i ↦ y₀ i.val, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    · rw [Finset.mem_Icc] at ht
      by_cases h1t : t ∈ Finset.Icc (-(a₁ : ℤ)) (b₁ : ℤ)
      · exact (h1 ⟨t, h1t⟩).trans (hy₁ ⟨t, h1t⟩).symm
      · have h2t : t ∈ Finset.Icc (-(a₂ : ℤ)) (b₂ : ℤ) := by
          rw [Finset.mem_Icc] at h1t ⊢; omega
        exact (h2 ⟨t, h2t⟩).trans (hy₂ ⟨t, h2t⟩).symm
    · have ht' : t ∈ Finset.Icc (-(a : ℤ)) (b : ℤ) := by
        rw [Finset.mem_Icc] at ht ⊢; omega
      exact (h ⟨t, ht'⟩).trans (hy₁ ⟨t, ht⟩)
    · have ht' : t ∈ Finset.Icc (-(a : ℤ)) (b : ℤ) := by
        rw [Finset.mem_Icc] at ht ⊢; omega
      exact (h ⟨t, ht'⟩).trans (hy₂ ⟨t, ht⟩)
  have hmeas_cyl : ∀ (a b : ℕ) (q : Finset.Icc (-(a : ℤ)) (b : ℤ) → Bool),
      MeasurableSet {y : ℤ → Bool |
        ∀ i : Finset.Icc (-(a : ℤ)) (b : ℤ), y i.val = q i} := fun a b q ↦ by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ ?_
    change MeasurableSet ((fun y : ℤ → Bool ↦ y i.val) ⁻¹' {q i})
    exact (measurable_pi_apply i.val) (measurableSet_singleton (q i))
  have hgen : (inferInstance : MeasurableSpace (ℤ → Bool)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨t, U, -, rfl⟩
      let a := t.natAbs
      have ht_mem : t ∈ Finset.Icc (-(a : ℤ)) (a : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdecomp : (Function.eval t ⁻¹' U : Set (ℤ → Bool)) =
          ⋃ q ∈ {q : Finset.Icc (-(a : ℤ)) (a : ℤ) → Bool | q ⟨t, ht_mem⟩ ∈ U},
            {y : ℤ → Bool | ∀ i : Finset.Icc (-(a : ℤ)) (a : ℤ), y i.val = q i} := by
        ext y
        simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
        exact ⟨fun hy ↦ ⟨fun i ↦ y i.val, hy, fun _ ↦ rfl⟩,
          fun ⟨q, hq, hyq⟩ ↦ by simpa [hyq ⟨t, ht_mem⟩] using hq⟩
      rw [hdecomp]
      exact MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨a, a, q, rfl⟩
    · rintro s ⟨a, b, q, rfl⟩; exact hmeas_cyl a b q
  have : IsProbabilityMeasure (ν.map (fun z i ↦ (z i).1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_proj_fst ℤ).aemeasurable).mpr inferInstance
  refine ext_of_generate_finite C hgen hpi (fun s ⟨a, b, q, hs⟩ ↦ ?_) (by simp)
  rw [hs, Measure.map_apply (measurable_proj_fst ℤ) (hmeas_cyl a b q),
    bernoulliHomMeasure_fairCoin_cyl]
  have hcard : (Finset.Icc (-(a : ℤ)) (b : ℤ)).card = a + b + 1 := by rw [Int.card_Icc]; omega
  rw [hcard]
  exact twoSidedGChainLaw_fst_Icc hrule hμ a b q

/-! ### Elementary MGF Inequality and Backward Majority-Propagation Bound -/

private lemma two_le_exp_add_exp_neg (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

private lemma two_mul_le_exp_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    2 * t ≤ Real.exp t - Real.exp (-t) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt f (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have h1 := (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    convert ((Real.hasDerivAt_exp x).sub h1).sub h2 using 1; ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt)
      (fun x ↦ by rw [(hderiv x).deriv]; linarith [two_le_exp_add_exp_neg x])
  have hf0 : f 0 ≤ f t := hmono ht
  dsimp only [f] at hf0; norm_num at hf0; linarith

/-- Elementary exponential MGF step bound for a biased `±1` spin with bias `α ≥ 0`. -/
theorem bhs_mgf_step_le {α : ℝ} (hα0 : 0 ≤ α) :
    (1 / 2 + α) * Real.exp (-α) + (1 / 2 - α) * Real.exp α ≤ Real.exp (-(α ^ 2)) := by
  let u : ℝ → ℝ := fun t ↦ (1 / 2 + t) * Real.exp (-t) + (1 / 2 - t) * Real.exp t
  let du : ℝ → ℝ := fun t ↦ (1 / 2 - t) * Real.exp (-t) - (1 / 2 + t) * Real.exp t
  have hdu : ∀ t : ℝ, HasDerivAt u (du t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 + x) 1 t := (hasDerivAt_id t).const_add (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) t := (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    convert (h1.mul h2).add (h3.mul (Real.hasDerivAt_exp t)) using 1
    dsimp only [du]; ring
  have hdu_le : ∀ t : ℝ, 0 ≤ t → du t ≤ -3 * t := fun t ht ↦ by
    have hA := two_le_exp_add_exp_neg t; have hB := two_mul_le_exp_sub_exp_neg ht
    dsimp only [du]; nlinarith
  have hu_anti : AntitoneOn u (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hdu t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdu t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rw [(hdu t).deriv]; linarith [hdu_le t ht0])
  have hu_le_one : ∀ t : ℝ, 0 ≤ t → u t ≤ 1 := fun t ht ↦ by
    have h := hu_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    dsimp only [u] at h; norm_num at h; exact h
  let g : ℝ → ℝ := fun t ↦ u t * Real.exp (t ^ 2)
  have hdg : ∀ t : ℝ, HasDerivAt g ((du t + 2 * t * u t) * Real.exp (t ^ 2)) t := fun t ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2))
        (Real.exp (t ^ 2) * (2 * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).exp
    convert (hdu t).mul hexp using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rw [(hdg t).deriv]
        have h1 := hdu_le t ht0; have h2 := hu_le_one t ht0
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)
  have hg_le : g α ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hα0 hα0
  have hg0 : g 0 = 1 := by dsimp only [g, u]; norm_num
  rw [hg0] at hg_le
  have hmul : u α * Real.exp (α ^ 2) ≤ 1 := hg_le
  calc u α = u α * Real.exp (α ^ 2) * Real.exp (-(α ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(α ^ 2)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-(α ^ 2)) := one_mul _

private def bhsYOfBack (w : ℕ → BHSAlphabet) : ℤ → Bool :=
  bhsEmbedPast (fun d ↦ (w (d + 1)).1)

private lemma bhsYOfBack_neg (w : ℕ → BHSAlphabet) {t : ℤ} (ht : t < 0) :
    bhsYOfBack w t = (w (-t).toNat).1 := by
  rw [bhsYOfBack, bhsEmbedPast_neg _ ht]; congr 2; omega

private lemma bhsYOfBack_twoSidedBackwardProj (z : ℤ → BHSAlphabet) {t : ℤ} (ht : t < 0) :
    bhsYOfBack (twoSidedBackwardProj z) t = (z t).1 := by
  rw [bhsYOfBack_neg _ ht, twoSidedBackwardProj_apply]; congr 2; omega

private lemma bhsC_subset_Icc_lookback (P k : ℕ) (y : ℤ → Bool) :
    bhsC P k y ⊆ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1) := by
  intro t ht
  rw [bhsC_def] at ht
  cases hs : bhsLastMark P (k + 1) y 0 with
  | none => simp [hs] at ht
  | some s =>
    simp only [hs] at ht
    split_ifs at ht with hcond
    · have ht_ioc := Finset.mem_Ioc.mp
        (bhsOpening_subset_Ioc (bhsHasValidBeginning_iff.mp hcond.1).2 ht)
      have hs_lb := ((bhsLastMark_eq_some_iff P (k + 1) y 0 s).mp hs).1
      rw [Finset.mem_Icc, bhsLookback_def]; omega
    · simp at ht

private lemma bhs_mgf_step_eval {α : ℝ} (hα0 : 0 ≤ α)
    {S₀ : Finset ℕ} {ξ₀ : ℝ} {s : ℤ} (hS₀ : S₀ ≠ ∅) (hs : s ≠ 0) (hξ : ξ₀ = 1 / 2 + α) :
    ∑ x₀ : Bool,
        (if S₀ = ∅ then (1 / 4 : ℝ)
          else if (0 < s ∧ x₀ = true) ∨ (s < 0 ∧ x₀ = false) then (1 / 2 : ℝ) * ξ₀
          else if (0 < s ∧ x₀ = false) ∨ (s < 0 ∧ x₀ = true) then (1 / 2 : ℝ) * (1 - ξ₀)
          else (1 / 4 : ℝ)) *
          Real.exp (-α * ((Int.sign s : ℤ) : ℝ) * (if x₀ then (1 : ℝ) else -1)) ≤
      (1 / 2 : ℝ) * Real.exp (-(α ^ 2)) := by
  rw [Fintype.sum_bool, ite_eq_right_iff.mpr (fun h ↦ absurd h hS₀),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hS₀), hξ]
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hnot : ¬ (0 < s) := by omega
    rw [Int.sign_eq_neg_one_of_neg hlt]
    simp only [hnot, hlt, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false,
      or_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
    have hcalc : (1 / 2 : ℝ) * (1 - (1 / 2 + α)) * Real.exp (-α * -1 * 1) +
        (1 / 2 : ℝ) * (1 / 2 + α) * Real.exp (-α * -1 * -1) =
        (1 / 2 : ℝ) * ((1 / 2 + α) * Real.exp (-α) + (1 / 2 - α) * Real.exp α) := by
      rw [show -α * (-1 : ℝ) * (1 : ℝ) = α by ring, show -α * (-1 : ℝ) * (-1 : ℝ) = -α by ring]
      ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (bhs_mgf_step_le hα0) (by norm_num)
  · exact absurd rfl hs
  · have hnot : ¬ (s < 0) := by omega
    rw [Int.sign_eq_one_of_pos hgt]
    simp only [hgt, hnot, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false,
      ↓reduceIte, Int.cast_one]
    have hcalc : (1 / 2 : ℝ) * (1 / 2 + α) * Real.exp (-α * 1 * 1) +
        (1 / 2 : ℝ) * (1 - (1 / 2 + α)) * Real.exp (-α * 1 * -1) =
        (1 / 2 : ℝ) * ((1 / 2 + α) * Real.exp (-α) + (1 / 2 - α) * Real.exp α) := by
      rw [show -α * (1 : ℝ) * (1 : ℝ) = -α by ring, show -α * (1 : ℝ) * (-1 : ℝ) = α by ring]
      ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (bhs_mgf_step_le hα0) (by norm_num)

private lemma bhs_pattern_mgf_bound {P : ℕ} (hP : 3 ≤ P) (k : ℕ)
    {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P))
      (isBHSRule_bhsRule hP).isDoeblinFunction μ)
    (φ : Fin (bhsLookback P (k + 2) + 1) → Bool)
    (hφ : bhsNested P k (bhsEmbedPast fun d ↦
      if h : d + 1 < bhsLookback P (k + 2) + 1 then φ ⟨d + 1, h⟩ else false)) :
    μ {w : ℕ → BHSAlphabet |
        TauCeti.Probability.prefixProj Bool (bhsLookback P (k + 2) + 1) (fun i ↦ (w i).1) = φ ∧
        majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) ≠
          majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w))} ≤
      (1 / 2 : ℝ≥0∞) ^ (bhsLookback P (k + 2) + 1) *
        ENNReal.ofReal (Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * (bhsBias P (k + 2)) ^ 2))) := by
  have : IsProbabilityMeasure μ := hμ.1
  let hrule := isBHSRule_bhsRule hP
  let g := bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)
  let hg := hrule.isDoeblinFunction
  let N := bhsLookback P (k + 2) + 1
  let α := bhsBias P (k + 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(α ^ 2)))
  let yφ : ℤ → Bool := bhsEmbedPast fun d ↦ if h : d + 1 < N then φ ⟨d + 1, h⟩ else false
  have hpurity := bhsNested_imp_opening_purity (by omega : 0 < P) hφ
  let C₁ := bhsC P k yφ; let C₂ := bhsC P (k + 1) yφ
  let S₁ : Finset ℕ := C₁.image (fun t ↦ (-t).toNat)
  let S₂ : Finset ℕ := C₂.image (fun t ↦ (-t).toNat)
  have hC₁_sub : C₁ ⊆ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1) := fun t ht ↦ by
    have h1 := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P k yφ ht)
    have hlt := bhsLookback_strictMono P (by omega : k + 1 < k + 2)
    exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
  have hC₂_sub : C₂ ⊆ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1) :=
    bhsC_subset_Icc_lookback P (k + 1) yφ
  have hneg_inj : ∀ {C : Finset ℤ}, (C ⊆ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1)) →
      Set.InjOn (fun t : ℤ ↦ (-t).toNat) C := fun hC a ha b hb hab ↦ by
    have := (Finset.mem_Icc.mp (hC ha)).2; have := (Finset.mem_Icc.mp (hC hb)).2
    dsimp only at hab; omega
  have hS₁_card : S₁.card = bhsOpenCard P (k + 1) :=
    (Finset.card_image_of_injOn (hneg_inj hC₁_sub)).trans hpurity.1
  have hS₂_odd : Odd S₂.card := (Finset.card_image_of_injOn (hneg_inj hC₂_sub)).symm ▸ hpurity.2.1
  have hS₂_nonempty : S₂.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦
    Nat.not_odd_zero (by rwa [h, Finset.card_empty] at hS₂_odd)
  have hS₁_lt_S₂ : ∀ d₁ ∈ S₁, ∀ d₂ ∈ S₂, d₁ < d₂ := fun d₁ hd₁ d₂ hd₂ ↦ by
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hd₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hd₂
    have hlt := hpurity.2.2.1 t₂ ht₂ t₁ ht₁
    have := (Finset.mem_Icc.mp (hC₁_sub ht₁)).2; have := (Finset.mem_Icc.mp (hC₂_sub ht₂)).2
    omega
  let rStop : ℕ := S₂.min' hS₂_nonempty
  have hrStop_lt_N : rStop < N := by
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S₂ hS₂_nonempty)
    have := Finset.mem_Icc.mp (hC₂_sub ht₂); omega
  have hS₁_lt_rStop : ∀ d₁ ∈ S₁, d₁ < rStop := fun d₁ hd₁ ↦
    hS₁_lt_S₂ d₁ hd₁ rStop (Finset.min'_mem S₂ hS₂_nonempty)
  have hrStop_le_S₂ : ∀ d₂ ∈ S₂, rStop ≤ d₂ := fun d₂ hd₂ ↦ Finset.min'_le S₂ d₂ hd₂
  let cyl : ℕ → Set (ℕ → BHSAlphabet) := fun r ↦
    {w | TauCeti.Probability.prefixProj Bool (N - r) (fun i ↦ (w i).1) =
      fun i ↦ φ ⟨r + i.val, by omega⟩}
  let S₁ge : ℕ → Finset ℕ := fun r ↦ S₁.filter (r ≤ ·)
  let F : ℕ → (ℕ → BHSAlphabet) → ℝ≥0∞ := fun r w ↦
    (cyl r).indicator (fun w ↦
      ENNReal.ofReal (Real.exp (-α *
        (majoritySign (fun u ↦ (w (u - r)).2) S₂ : ℝ) *
        (spinSum (fun u ↦ (w (u - r)).2) (S₁ge r) : ℝ)))) w
  have hcyl_meas : ∀ r, MeasurableSet (cyl r) := fun r ↦
    ((TauCeti.Probability.measurable_prefixProj (N - r)).comp (measurable_proj_fst ℕ))
      (measurableSet_singleton _)
  have hF_meas : ∀ r, Measurable (F r) := fun r ↦ by
    refine Measurable.indicator ?_ (hcyl_meas r)
    have hm_spin : ∀ A : Finset ℕ, Measurable (fun w : ℕ → BHSAlphabet ↦
        spinSum (fun u ↦ (w (u - r)).2) A) := fun A ↦ by
      simp only [spinSum_def]
      exact Finset.measurable_sum A fun u _ ↦
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℤ) else -1)).comp
          (measurable_snd.comp (measurable_pi_apply (u - r)))
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_of_countable fun z : ℤ ↦ (Int.sign z : ℝ)).comp
        (hm_spin S₂))).mul ((measurable_of_countable fun z : ℤ ↦ (z : ℝ)).comp
          (hm_spin (S₁ge r)))))
  have hcyl_prepend : ∀ {r : ℕ} (hr : r < N) (y₀ x₀ : Bool) (w : ℕ → BHSAlphabet),
      prependSymbol (y₀, x₀) w ∈ cyl r ↔ y₀ = φ ⟨r, hr⟩ ∧ w ∈ cyl (r + 1) := by
    intro r hr y₀ x₀ w
    simp only [cyl, mem_ofPred_eq, funext_iff, TauCeti.Probability.prefixProj_apply]
    constructor
    · intro h
      refine ⟨by simpa using h ⟨0, by omega⟩, fun ⟨i, hi⟩ ↦ by
        simpa [show r + (i + 1) = r + 1 + i by omega] using h ⟨i + 1, by omega⟩⟩
    · rintro ⟨hy, hw⟩ ⟨i, hi⟩
      cases i with
      | zero => simpa using hy
      | succ j => simpa [show r + (j + 1) = r + 1 + j by omega] using hw ⟨j, by omega⟩
  have hy_agree : ∀ (w : ℕ → BHSAlphabet),
      TauCeti.Probability.prefixProj Bool N (fun i ↦ (w i).1) = φ →
      ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1), bhsYOfBack w t = yφ t := by
    intro w hw t ht
    rw [Finset.mem_Icc] at ht
    rw [bhsYOfBack_neg w (by omega)]
    have h1 := congrFun hw ⟨(-t).toNat, by omega⟩
    simp only [TauCeti.Probability.prefixProj_apply] at h1
    rw [h1]; dsimp only [yφ]
    rw [bhsEmbedPast_neg _ (by omega), dite_eq_left (by omega)]
    congr 1; ext; dsimp only; omega
  have hS₁ge_step : ∀ r, (r ∈ S₁ → S₁ge r = insert r (S₁ge (r + 1))) ∧
      (r ∉ S₁ → S₁ge r = S₁ge (r + 1)) := fun r ↦ by
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · ext u; simp only [S₁ge, Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hu, hle⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, by omega⟩
      · rcases h with rfl | ⟨hu, hle⟩
        · exact ⟨hr, le_rfl⟩
        · exact ⟨hu, by omega⟩
    · ext u; simp only [S₁ge, Finset.mem_filter]
      refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, by omega⟩⟩
      by_contra hlt; exact hr ((show u = r by omega) ▸ hu)
  have hstep_le : ∀ {r : ℕ} (hr : r < rStop) (ρ : Measure (ℕ → BHSAlphabet)),
      ∫⁻ w, F r w ∂(dualTransferOp g hg ρ) ≤
        (1 / 2 : ℝ≥0∞) * (if r ∈ S₁ then c else 1) * ∫⁻ w, F (r + 1) w ∂ρ := by
    intro r hr ρ
    rw [lintegral_dualTransferOp g hg ρ (hF_meas r), ← lintegral_const_mul _ (hF_meas (r + 1))]
    refine lintegral_mono fun w ↦ ?_
    rw [Fintype.sum_prod_type]
    have hrN : r < N := lt_trans hr hrStop_lt_N
    by_cases hw : w ∈ cyl (r + 1)
    · have hother : ∀ y₀ : Bool, y₀ ≠ φ ⟨r, hrN⟩ →
          (∑ x₀ : Bool, ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) *
            F r (prependSymbol (y₀, x₀) w)) = 0 := fun y₀ hy ↦
        Finset.sum_eq_zero fun x₀ _ ↦ by
          simp [F, Set.indicator_of_notMem (fun h ↦ hy ((hcyl_prepend hrN y₀ x₀ w).mp h).1)]
      rw [Finset.sum_eq_single (φ ⟨r, hrN⟩) (fun y₀ _ hy ↦ hother y₀ hy)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      let y₀ := φ ⟨r, hrN⟩
      change (∑ x₀ : Bool,
          ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) * F r (prependSymbol (y₀, x₀) w)) ≤ _
      have hm_S₂ : ∀ x₀ : Bool,
          majoritySign (fun u ↦ (prependSymbol (y₀, x₀) w (u - r)).2) S₂ =
            majoritySign (fun u ↦ (w (u - (r + 1))).2) S₂ := fun x₀ ↦
        majoritySign_congr fun u hu ↦ by
          have hru : r < u := lt_of_lt_of_le hr (hrStop_le_S₂ u hu)
          rw [show u - r = (u - (r + 1)) + 1 by omega, prependSymbol_succ]
      by_cases hrS₁ : r ∈ S₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrS₁ h)]
        have hspin_split : ∀ x₀ : Bool,
            spinSum (fun u ↦ (prependSymbol (y₀, x₀) w (u - r)).2) (S₁ge r) =
              (if x₀ then (1 : ℤ) else -1) +
                spinSum (fun u ↦ (w (u - (r + 1))).2) (S₁ge (r + 1)) := fun x₀ ↦ by
          rw [(hS₁ge_step r).1 hrS₁, spinSum_def, Finset.sum_insert (by simp [S₁ge]), Nat.sub_self,
            prependSymbol_zero, spinSum_def]
          congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
          have := (Finset.mem_filter.mp hu).2
          rw [show u - r = (u - (r + 1)) + 1 by omega, prependSymbol_succ]
        let σ : ℤ := majoritySign (fun u ↦ (w (u - (r + 1))).2) S₂
        have hF_split : ∀ x₀ : Bool,
            F r (prependSymbol (y₀, x₀) w) =
              ENNReal.ofReal (Real.exp (-α * (σ : ℝ) * (if x₀ then (1 : ℝ) else -1))) *
                F (r + 1) w := fun x₀ ↦ by
          have hmem : prependSymbol (y₀, x₀) w ∈ cyl r := (hcyl_prepend hrN y₀ x₀ w).mpr ⟨rfl, hw⟩
          simp only [F, Set.indicator_of_mem hmem, Set.indicator_of_mem hw, hm_S₂, hspin_split]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; push_cast
          cases x₀
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · simp only [↓reduceIte]; ring
        simp_rw [hF_split, ← mul_assoc, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        let wFull : ℕ → BHSAlphabet :=
          prependWord (fun i : Fin r ↦ (φ ⟨i.val, lt_trans i.isLt hrN⟩, false))
            (prependSymbol (y₀, false) w)
        have hwFull_pref : TauCeti.Probability.prefixProj Bool N (fun i ↦ (wFull i).1) = φ := by
          ext ⟨i, hi⟩; simp only [TauCeti.Probability.prefixProj_apply, wFull]
          by_cases hir : i < r
          · simp [prependWord_of_lt _ _ hir]
          · rw [prependWord_of_ge _ _ (not_lt.mp hir)]
            by_cases hieq : i = r
            · subst hieq; simp [y₀]
            · rw [show i - r = (i - (r + 1)) + 1 by omega, prependSymbol_succ]
              have hwi := congrFun hw ⟨i - (r + 1), by omega⟩
              simp only [TauCeti.Probability.prefixProj_apply] at hwi
              rw [hwi]; congr 1; ext; dsimp only; omega
        have hyFull_eq := hy_agree wFull hwFull_pref
        have hnestFull := (bhsNested_depends_on_neg P k hyFull_eq).1.mpr hφ
        have hC₁Full : bhsC P k (bhsYOfBack wFull) = C₁ :=
          (bhsNested_depends_on_neg P k hyFull_eq).2
        have hC₂Full : bhsC P (k + 1) (bhsYOfBack wFull) = C₂ := bhsC_congr_Icc P (k + 1) hyFull_eq
        have hr_mem_C₁ : -(r : ℤ) ∈ bhsC P k (bhsYOfBack wFull) := by
          rw [hC₁Full]; obtain ⟨t, ht, htr⟩ := Finset.mem_image.mp hrS₁
          have := (Finset.mem_Icc.mp (hC₁_sub ht)).2; rwa [show -(r : ℤ) = t by omega]
        obtain ⟨_, hdepFull, hxiFull⟩ :=
          (bhsNested_imp_opening_purity (by omega : 0 < P) hnestFull).2.2.2 (-(r : ℤ)) hr_mem_C₁
        have htail_eq : (fun d : ℕ ↦ bhsYOfBack wFull (-(r : ℤ) - 1 - (d : ℤ))) =
            (fun d : ℕ ↦ (w d).1) := by
          ext d; rw [bhsYOfBack_neg wFull (by omega),
            show (-(-(r : ℤ) - 1 - (d : ℤ))).toNat = r + (d + 1) by omega]
          dsimp only [wFull]
          rw [prependWord_of_ge _ _ (by omega : r ≤ r + (d + 1)),
            show r + (d + 1) - r = d + 1 by omega, prependSymbol_succ]
        have hXi_val : bhsRuleXi P (fun d ↦ (w d).1) = 1 / 2 + α := htail_eq ▸ hxiFull
        have hS_val : bhsRuleS P (fun d ↦ (w d).1) = S₂.image (· - r) := by
          rw [hC₂Full] at hdepFull; ext d
          have h1 := Finset.ext_iff.mp hdepFull (-(r : ℤ) - (d : ℤ))
          rw [mem_bhsDependencySet_iff, htail_eq] at h1
          have hiff : d ∈ bhsRuleS P (fun m ↦ (w m).1) ↔ -(r : ℤ) - (d : ℤ) ∈ C₂ := by
            rw [← h1]
            exact ⟨fun hd ↦ ⟨d, hd, rfl⟩, fun ⟨d', hd', heq⟩ ↦ (show d' = d by omega) ▸ hd'⟩
          rw [hiff, Finset.mem_image]
          refine ⟨fun hm ↦ ⟨r +
            d, Finset.mem_image.mpr ⟨-(r : ℤ) - (d : ℤ), hm, by omega⟩, by omega⟩,
            fun ⟨u, hu, heq⟩ ↦ ?_⟩
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
          have hlt_u : r < (-t).toNat := lt_of_lt_of_le hr (hrStop_le_S₂ _ hu)
          have := (Finset.mem_Icc.mp (hC₂_sub ht)).2
          rwa [← heq, show -(r : ℤ) - (((-t).toNat - r : ℕ) : ℤ) = t by omega]
        have hS_ne : bhsRuleS P (fun d ↦ (w d).1) ≠ ∅ :=
          hS_val.symm ▸ Finset.Nonempty.ne_empty (hS₂_nonempty.image _)
        have hspin_eq : ∀ x₀ : Bool,
            spinSum (fun m ↦ (prependSymbol (y₀, x₀) w m).2) (bhsRuleS P (fun d ↦ (w d).1)) =
              spinSum (fun u ↦ (w (u - (r + 1))).2) S₂ := fun x₀ ↦ by
          rw [hS_val, spinSum_def, spinSum_def, Finset.sum_image]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hru : r < u := lt_of_lt_of_le hr (hrStop_le_S₂ u hu)
            rw [show u - r = (u - (r + 1)) + 1 by omega, prependSymbol_succ]
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := lt_of_lt_of_le hr (hrStop_le_S₂ u₁ hu₁)
            have h2 := lt_of_lt_of_le hr (hrStop_le_S₂ u₂ hu₂)
            dsimp only at heq; omega
        have hreal_sum : ∀ x₀ : Bool,
            ENNReal.ofReal (g (prependSymbol (y₀, x₀) w)) *
                ENNReal.ofReal (Real.exp (-α * (σ : ℝ) * (if x₀ then (1 : ℝ) else -1))) =
              ENNReal.ofReal (g (prependSymbol (y₀, x₀) w) *
                Real.exp (-α * (σ : ℝ) * (if x₀ then (1 : ℝ) else -1))) := fun x₀ ↦
          (ENNReal.ofReal_mul (hg.nonneg _)).symm
        simp_rw [hreal_sum]
        rw [← ENNReal.ofReal_sum_of_nonneg (f := fun x₀ : Bool ↦
            g (prependSymbol (y₀, x₀) w) *
              Real.exp (-α * (σ : ℝ) * (if x₀ then (1 : ℝ) else -1)))
          (fun x₀ _ ↦ mul_nonneg (hg.nonneg _) (Real.exp_pos _).le)]
        rw [← ofReal_half, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg_rew : ∀ x₀ : Bool,
            g (prependSymbol (y₀, x₀) w) =
              if bhsRuleS P (fun d ↦ (w d).1) = ∅ then (1 / 4 : ℝ)
              else if (0 < spinSum (fun u ↦ (w (u - (r + 1))).2) S₂ ∧ x₀ = true) ∨
                  (spinSum (fun u ↦ (w (u - (r + 1))).2) S₂ < 0 ∧ x₀ = false)
                then (1 / 2 : ℝ) * bhsRuleXi P (fun d ↦ (w d).1)
              else if (0 < spinSum (fun u ↦ (w (u - (r + 1))).2) S₂ ∧ x₀ = false) ∨
                  (spinSum (fun u ↦ (w (u - (r + 1))).2) S₂ < 0 ∧ x₀ = true)
                then (1 / 2 : ℝ) * (1 - bhsRuleXi P (fun d ↦ (w d).1))
              else (1 / 4 : ℝ) := fun x₀ ↦ by
          dsimp only [g]; rw [bhsTransitionFun_def]
          simp only [prependSymbol_succ, prependSymbol_zero, hspin_eq x₀]
        simp_rw [hg_rew]
        exact bhs_mgf_step_eval (bhsBias_pos P (k + 2)).le hS_ne
          (odd_card_spinSum_ne_zero hS₂_odd) hXi_val
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrS₁), mul_one]
        have hF_eq : ∀ x₀ : Bool, F r (prependSymbol (y₀, x₀) w) = F (r + 1) w := fun x₀ ↦ by
          have hmem : prependSymbol (y₀, x₀) w ∈ cyl r := (hcyl_prepend hrN y₀ x₀ w).mpr ⟨rfl, hw⟩
          simp only [F, Set.indicator_of_mem hmem, Set.indicator_of_mem hw, hm_S₂,
            (hS₁ge_step r).2 hrS₁]
          congr 4; simp only [spinSum_def]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have := (Finset.mem_filter.mp hu).2
          rw [show u - r = (u - (r + 1)) + 1 by omega, prependSymbol_succ]
        simp_rw [hF_eq, ← Finset.sum_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg (f := fun x₀ : Bool ↦ g (prependSymbol (y₀, x₀) w))
          (fun x₀ _ ↦ hg.nonneg _),
          show (∑ x₀ : Bool, g (prependSymbol (y₀, x₀) w)) = 1 / 2 from
            bhsTransitionFun_sum_x hrule.1 (bhsRuleXi P) w y₀, ofReal_half]
    · have hzero : ∀ (y₀ x₀ : Bool), F r (prependSymbol (y₀, x₀) w) = 0 := fun y₀ x₀ ↦
        Set.indicator_of_notMem (fun h ↦ hw ((hcyl_prepend hrN y₀ x₀ w).mp h).2) _
      simp only [hzero, mul_zero, Finset.sum_const_zero]
      exact bot_le
  let ν := μ.map ((TauCeti.Probability.shift BHSAlphabet)^[N])
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      ((TauCeti.Probability.measurable_shift (α := BHSAlphabet)).iterate N).aemeasurable).mpr hμ.1
  have hind : ∀ m ≤ rStop,
      ∫⁻ w, F (rStop - m) w ∂((dualTransferOp g hg)^[N - (rStop - m)] ν) ≤
        (1 / 2 : ℝ≥0∞) ^ (N - (rStop - m)) * c ^ (S₁ge (rStop - m)).card := fun m hm ↦ by
    induction m with
    | zero =>
      simp only [Nat.sub_zero]
      have hemp : S₁ge rStop = ∅ := by
        ext u; simp only [S₁ge, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu; have := hS₁_lt_rStop u hu; omega
      have hFr : F rStop = (cyl rStop).indicator 1 := by
        ext w; by_cases hw : w ∈ cyl rStop
        · simp [F, hemp, spinSum_def, Set.indicator_of_mem hw]
        · simp [F, Set.indicator_of_notMem hw]
      rw [hFr, hemp, Finset.card_empty, pow_zero, mul_one,
        lintegral_indicator_one (hcyl_meas rStop)]
      exact (dualTransferOp_iterate_y_prefix hrule ν (N - rStop) _).le
    | succ m ih =>
      let r := rStop - (m + 1)
      have hr_lt : r < rStop := by omega
      have hr1 : r + 1 = rStop - m := by omega
      have hNsub : N - r = (N - (r + 1)) + 1 := by omega
      change ∫⁻ w, F r w ∂((dualTransferOp g hg)^[N - r] ν) ≤
        (1 / 2 : ℝ≥0∞) ^ (N - r) * c ^ (S₁ge r).card
      rw [hNsub, Function.iterate_succ_apply']
      refine (hstep_le hr_lt _).trans ?_
      rw [hr1]
      calc (1 / 2 : ℝ≥0∞) * (if r ∈ S₁ then c else 1) *
              ∫⁻ w, F (rStop - m) w ∂((dualTransferOp g hg)^[N - (rStop - m)] ν)
          ≤ (1 / 2 : ℝ≥0∞) * (if r ∈ S₁ then c else 1) *
              ((1 / 2 : ℝ≥0∞) ^ (N - (rStop - m)) * c ^ (S₁ge (rStop - m)).card) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) bot_le
        _ = (1 / 2 : ℝ≥0∞) ^ (N - (rStop - m) + 1) *
              ((if r ∈ S₁ then c else 1) * c ^ (S₁ge (rStop - m)).card) := by
            rw [pow_succ' (1 / 2 : ℝ≥0∞)]; ring
        _ = (1 / 2 : ℝ≥0∞) ^ (N - (rStop - m) + 1) * c ^ (S₁ge r).card := by
            congr 1; rw [← hr1]
            by_cases hrS₁ : r ∈ S₁
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrS₁ h), (hS₁ge_step r).1 hrS₁,
                Finset.card_insert_of_notMem (by simp [S₁ge]), pow_succ']
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrS₁), one_mul, (hS₁ge_step r).2 hrS₁]
  have hF0_bound := hind rStop le_rfl
  simp only [Nat.sub_self, Nat.sub_zero] at hF0_bound
  have hS₁ge0 : S₁ge 0 = S₁ := by ext u; simp [S₁ge]
  rw [hS₁ge0, hS₁_card, (hμ.2 N (by omega)).2] at hF0_bound
  have hpow_exp : c ^ bhsOpenCard P (k + 1) =
      ENNReal.ofReal (Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * α ^ 2))) := by
    dsimp only [c]; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2; ring
  rw [hpow_exp] at hF0_bound
  let A : Set (ℕ → BHSAlphabet) :=
    {w | TauCeti.Probability.prefixProj Bool N (fun i ↦ (w i).1) = φ ∧
      majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) ≠
        majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w))}
  have hA_meas : MeasurableSet A := by
    let π := TauCeti.Probability.prefixProj BHSAlphabet N
    have hdep : ∀ w₁ w₂, π w₁ = π w₂ → (w₁ ∈ A ↔ w₂ ∈ A) := fun w₁ w₂ hπ ↦ by
      have hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1),
          bhsYOfBack w₁ t = bhsYOfBack w₂ t := fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        rw [bhsYOfBack_neg w₁ (by omega), bhsYOfBack_neg w₂ (by omega)]
        exact congrArg Prod.fst (congrFun hπ ⟨(-t).toNat, by omega⟩)
      have hpref : TauCeti.Probability.prefixProj Bool N (fun i ↦ (w₁ i).1) =
          TauCeti.Probability.prefixProj Bool N (fun i ↦ (w₂ i).1) := by
        ext i; exact congrArg Prod.fst (congrFun hπ i)
      have hm1 : majoritySign (fun i ↦ (w₁ (-i).toNat).2) (bhsC P k (bhsYOfBack w₁)) =
          majoritySign (fun i ↦ (w₂ (-i).toNat).2) (bhsC P k (bhsYOfBack w₂)) := by
        rw [(bhsNested_depends_on_neg P k hy).2]
        refine majoritySign_congr fun i hi ↦ ?_
        have := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P k _ hi)
        have := bhsLookback_strictMono P (by omega : k + 1 < k + 2)
        exact congrArg Prod.snd (congrFun hπ ⟨(-i).toNat, by omega⟩)
      have hm2 : majoritySign (fun i ↦ (w₁ (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w₁)) =
          majoritySign (fun i ↦ (w₂ (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w₂)) := by
        rw [bhsC_congr_Icc P (k + 1) hy]
        refine majoritySign_congr fun i hi ↦ ?_
        have hhi := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P (k + 1) _ hi)
        rw [show k + 1 + 1 = k + 2 from rfl] at hhi
        exact congrArg Prod.snd (congrFun hπ ⟨(-i).toNat, by omega⟩)
      simp only [A, mem_ofPred_eq, hpref, hm1, hm2]
    have hEq : A = π ⁻¹' (π '' A) := by
      ext w; exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨w', hw', heq⟩ ↦ (hdep w' w heq).mp hw'⟩
    rw [hEq]
    exact (TauCeti.Probability.measurable_prefixProj N) (Set.toFinite (π '' A)).measurableSet
  have hA_le_F0 : ∀ w : ℕ → BHSAlphabet, A.indicator 1 w ≤ F 0 w := fun w ↦ by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, Pi.one_apply]
      have hwcyl : w ∈ cyl 0 := by simpa [cyl, Nat.sub_zero, zero_add] using hw.1
      simp only [F, Set.indicator_of_mem hwcyl, Nat.sub_zero, hS₁ge0]
      have hyw := hy_agree w hw.1
      have hC₁w : bhsC P k (bhsYOfBack w) = C₁ := (bhsNested_depends_on_neg P k hyw).2
      have hC₂w : bhsC P (k + 1) (bhsYOfBack w) = C₂ := bhsC_congr_Icc P (k + 1) hyw
      have hspin1 : spinSum (fun u ↦ (w u).2) S₁ = spinSum (fun i ↦ (w (-i).toNat).2) C₁ :=
        Finset.sum_image (hneg_inj hC₁_sub)
      have hspin2 : spinSum (fun u ↦ (w u).2) S₂ = spinSum (fun i ↦ (w (-i).toNat).2) C₂ :=
        Finset.sum_image (hneg_inj hC₂_sub)
      have hne_maj : majoritySign (fun u ↦ (w u).2) S₁ ≠ majoritySign (fun u ↦ (w u).2) S₂ := by
        have hw2 := hw.2
        rw [hC₁w, hC₂w] at hw2
        simpa only [majoritySign_def, hspin1, hspin2] using hw2
      have hS₁_odd : Odd S₁.card := hS₁_card.symm ▸ odd_bhsOpenCard (by omega) (k + 1)
      have hprod_nonpos : (majoritySign (fun u ↦ (w u).2) S₂ : ℝ) *
          (spinSum (fun u ↦ (w u).2) S₁ : ℝ) ≤ 0 := by
        rcases majoritySign_mem_of_odd (fun u ↦ (w u).2) hS₁_odd with h1 | h1 <;>
          rcases majoritySign_mem_of_odd (fun u ↦ (w u).2) hS₂_odd with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_maj
        · rw [h2, Int.cast_neg, Int.cast_one]
          have hp : (0 : ℝ) < (spinSum (fun u ↦ (w u).2) S₁ : ℝ) := by
            exact_mod_cast Int.sign_eq_one_iff_pos.mp h1
          linarith
        · rw [h2, Int.cast_one]
          have hn : (spinSum (fun u ↦ (w u).2) S₁ : ℝ) < 0 := by
            exact_mod_cast Int.sign_eq_neg_one_iff_neg.mp h1
          linarith
        · exact absurd (h1.trans h2.symm) hne_maj
      have hexp_ge : 1 ≤ Real.exp (-α * (majoritySign (fun u ↦ (w u).2) S₂ : ℝ) *
          (spinSum (fun u ↦ (w u).2) S₁ : ℝ)) := by
        rw [Real.one_le_exp_iff]; have := (bhsBias_pos P (k + 2)).le; nlinarith
      simpa using ENNReal.ofReal_le_ofReal hexp_ge
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  change μ A ≤ _
  calc μ A = ∫⁻ w, A.indicator 1 w ∂μ := (lintegral_indicator_one hA_meas).symm
    _ ≤ ∫⁻ w, F 0 w ∂μ := lintegral_mono hA_le_F0
    _ ≤ _ := hF0_bound

/-- Backward exponential MGF majority-propagation bound across nested BHS openings `bhsC P k` and
`bhsC P (k + 1)` for any `g`-chain `μ` of the BHS transition rule. -/
theorem twoSidedGChainLaw_bhsNested_majoritySign_ne_le {P : ℕ} (hP : 3 ≤ P)
    {μ : Measure (ℕ → BHSAlphabet)}
    (hμ : isGChain (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P))
      (isBHSRule_bhsRule hP).isDoeblinFunction μ) (k : ℕ) :
    twoSidedGChainLaw (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P))
        (isBHSRule_bhsRule hP).isDoeblinFunction μ
        {z : ℤ → BHSAlphabet | bhsNested P k (fun i ↦ (z i).1) ∧
          majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) ≠
            majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1))} ≤
      ENNReal.ofReal (Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * (bhsBias P (k + 2)) ^ 2))) := by
  classical
  let N := bhsLookback P (k + 2) + 1
  let E : Set (ℕ → BHSAlphabet) :=
    {w | bhsNested P k (bhsYOfBack w) ∧
      majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) ≠
        majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w))}
  have hpre : {z : ℤ → BHSAlphabet | bhsNested P k (fun i ↦ (z i).1) ∧
      majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) ≠
        majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1))} =
      twoSidedBackwardProj ⁻¹' E := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, E]
    have hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1),
        (z t).1 = bhsYOfBack (twoSidedBackwardProj z) t := fun t ht ↦
      (bhsYOfBack_twoSidedBackwardProj z (by have := (Finset.mem_Icc.mp ht).2; omega)).symm
    have hm1 : majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) =
        majoritySign (fun i ↦ (twoSidedBackwardProj z (-i).toNat).2)
          (bhsC P k (bhsYOfBack (twoSidedBackwardProj z))) := by
      rw [(bhsNested_depends_on_neg P k hy).2]
      refine majoritySign_congr fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P k _ hi)).2
      rw [twoSidedBackwardProj_apply, show -((-i).toNat : ℤ) = i by omega]
    have hm2 : majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1)) =
        majoritySign (fun i ↦ (twoSidedBackwardProj z (-i).toNat).2)
          (bhsC P (k + 1) (bhsYOfBack (twoSidedBackwardProj z))) := by
      rw [bhsC_congr_Icc P (k + 1) hy]
      refine majoritySign_congr fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P (k + 1) _ hi)).2
      rw [twoSidedBackwardProj_apply, show -((-i).toNat : ℤ) = i by omega]
    rw [(bhsNested_depends_on_neg P k hy).1, hm1, hm2]
  have hE_meas : MeasurableSet E := by
    let π := TauCeti.Probability.prefixProj BHSAlphabet N
    have hdep : ∀ w₁ w₂, π w₁ = π w₂ → (w₁ ∈ E ↔ w₂ ∈ E) := fun w₁ w₂ hπ ↦ by
      have hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 2) : ℤ)) (-1),
          bhsYOfBack w₁ t = bhsYOfBack w₂ t := fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        rw [bhsYOfBack_neg w₁ (by omega), bhsYOfBack_neg w₂ (by omega)]
        exact congrArg Prod.fst (congrFun hπ ⟨(-t).toNat, by omega⟩)
      have hm1 : majoritySign (fun i ↦ (w₁ (-i).toNat).2) (bhsC P k (bhsYOfBack w₁)) =
          majoritySign (fun i ↦ (w₂ (-i).toNat).2) (bhsC P k (bhsYOfBack w₂)) := by
        rw [(bhsNested_depends_on_neg P k hy).2]
        refine majoritySign_congr fun i hi ↦ ?_
        have := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P k _ hi)
        have := bhsLookback_strictMono P (by omega : k + 1 < k + 2)
        exact congrArg Prod.snd (congrFun hπ ⟨(-i).toNat, by omega⟩)
      have hm2 : majoritySign (fun i ↦ (w₁ (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w₁)) =
          majoritySign (fun i ↦ (w₂ (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w₂)) := by
        rw [bhsC_congr_Icc P (k + 1) hy]
        refine majoritySign_congr fun i hi ↦ ?_
        have hhi := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P (k + 1) _ hi)
        rw [show k + 1 + 1 = k + 2 from rfl] at hhi
        exact congrArg Prod.snd (congrFun hπ ⟨(-i).toNat, by omega⟩)
      simp only [E, mem_ofPred_eq, (bhsNested_depends_on_neg P k hy).1, hm1, hm2]
    have hEq : E = π ⁻¹' (π '' E) := by
      ext w; exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨w', hw', heq⟩ ↦ (hdep w' w heq).mp hw'⟩
    rw [hEq]
    exact (TauCeti.Probability.measurable_prefixProj N) (Set.toFinite (π '' E)).measurableSet
  rw [hpre, ← Measure.map_apply measurable_twoSidedBackwardProj hE_meas,
    map_twoSidedBackwardProj_twoSidedGChainLaw]
  let good : Finset (Fin N → Bool) := Finset.univ.filter fun φ ↦
    bhsNested P k (bhsEmbedPast fun d ↦ if h : d + 1 < N then φ ⟨d + 1, h⟩ else false)
  have hsub : E ⊆ ⋃ φ ∈ good, {w : ℕ → BHSAlphabet |
      TauCeti.Probability.prefixProj Bool N (fun i ↦ (w i).1) = φ ∧
      majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) ≠
        majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w))} := fun w hw ↦ by
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) ⟨rfl, hw.2⟩
    refine (bhsNested_depends_on_neg P k (fun t ht ↦ ?_)).1.mp hw.1
    rw [Finset.mem_Icc] at ht
    rw [bhsYOfBack_neg w (by omega), bhsEmbedPast_neg _ (by omega), dite_eq_left (by omega)]
    simp only [TauCeti.Probability.prefixProj_apply]
    congr 2; omega
  let B := ENNReal.ofReal (Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * (bhsBias P (k + 2)) ^ 2)))
  calc μ E
      ≤ ∑ φ ∈ good, μ {w : ℕ → BHSAlphabet |
          TauCeti.Probability.prefixProj Bool N (fun i ↦ (w i).1) = φ ∧
          majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) ≠
            majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P (k + 1) (bhsYOfBack w))} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _φ ∈ good, (1 / 2 : ℝ≥0∞) ^ N * B :=
        Finset.sum_le_sum fun φ hφ ↦ bhs_pattern_mgf_bound hP k hμ φ (Finset.mem_filter.mp hφ).2
    _ ≤ ∑ _φ : Fin N → Bool, (1 / 2 : ℝ≥0∞) ^ N * B :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ((2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) ^ N * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    _ = B := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-! ### Opening Majority Observable and Shift-Invariant Tail Signature -/

/-- Level-`k` opening majority sign evaluated directly on a one-sided history
`w : ℕ → BHSAlphabet`. -/
def bhsOpenSignAt (P k : ℕ) (w : ℕ → BHSAlphabet) : ℤ :=
  majoritySign (fun i ↦ (w (-i).toNat).2)
    (bhsC P k (bhsEmbedPast (fun d ↦ (w (d + 1)).1)))

/-- Definitional expansion of `bhsOpenSignAt`. -/
theorem bhsOpenSignAt_def (P k : ℕ) (w : ℕ → BHSAlphabet) :
    bhsOpenSignAt P k w =
      majoritySign (fun i ↦ (w (-i).toNat).2)
        (bhsC P k (bhsEmbedPast (fun d ↦ (w (d + 1)).1))) := by rfl

/-- Measurability of `bhsOpenSignAt P k`. -/
theorem measurable_bhsOpenSignAt (P k : ℕ) : Measurable (bhsOpenSignAt P k) := by
  let N := bhsLookback P (k + 1) + 1
  let π := TauCeti.Probability.prefixProj BHSAlphabet N
  have hdep : ∀ w₁ w₂ : ℕ → BHSAlphabet, π w₁ = π w₂ →
      bhsOpenSignAt P k w₁ = bhsOpenSignAt P k w₂ := fun w₁ w₂ hπ ↦ by
    have hy : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1),
        bhsYOfBack w₁ t = bhsYOfBack w₂ t := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      rw [bhsYOfBack_neg w₁ (by omega), bhsYOfBack_neg w₂ (by omega)]
      exact congrArg Prod.fst (congrFun hπ ⟨(-t).toNat, by omega⟩)
    simp only [bhsOpenSignAt_def]
    change majoritySign (fun i ↦ (w₁ (-i).toNat).2) (bhsC P k (bhsYOfBack w₁)) =
      majoritySign (fun i ↦ (w₂ (-i).toNat).2) (bhsC P k (bhsYOfBack w₂))
    rw [bhsC_congr_Icc P k hy]
    refine majoritySign_congr fun i hi ↦ ?_
    have := Finset.mem_Icc.mp (bhsC_subset_Icc_lookback P k _ hi)
    exact congrArg Prod.snd (congrFun hπ ⟨(-i).toNat, by omega⟩)
  intro S _
  have hEq : bhsOpenSignAt P k ⁻¹' S = π ⁻¹' (π '' (bhsOpenSignAt P k ⁻¹' S)) := by
    ext w
    exact ⟨fun hw ↦ ⟨w, hw, rfl⟩,
      fun ⟨w', hw', heq⟩ ↦ by simpa [mem_preimage, hdep w' w heq] using hw'⟩
  rw [hEq]
  exact (TauCeti.Probability.measurable_prefixProj N) (Set.toFinite _).measurableSet

/-- Spin-flip antisymmetry of `bhsOpenSignAt` under `bhsInvM`. -/
theorem bhsOpenSignAt_bhsInvM (P k : ℕ) (w : ℕ → BHSAlphabet) :
    bhsOpenSignAt P k (bhsInvM w) = -bhsOpenSignAt P k w := by
  simp only [bhsOpenSignAt_def, bhsInvM_apply, majoritySign_def]
  have hspin : spinSum (fun i ↦ !(w (-i).toNat).2)
        (bhsC P k (bhsEmbedPast fun d ↦ (w (d + 1)).1)) =
      -spinSum (fun i ↦ (w (-i).toNat).2)
        (bhsC P k (bhsEmbedPast fun d ↦ (w (d + 1)).1)) := by
    simp only [spinSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases (w (-i).toNat).2 <;> rfl
  rw [hspin, Int.sign_neg]

/-- Shift-invariant asymptotic tail signature `X : (ℕ → BHSAlphabet) → ℤ` defined as the eventual
common limit of `bhsOpenSignAt P k (shift^[m] w)` as `k → ∞` and then `m → ∞` (or `0` if it does
not stabilize to `±1`). -/
noncomputable def bhsTailSignature (P : ℕ) (w : ℕ → BHSAlphabet) : ℤ :=
  @ite ℤ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = 1)
    (Classical.propDecidable _) 1
    (@ite ℤ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1)
      (Classical.propDecidable _) (-1) 0)

/-- Definitional expansion of `bhsTailSignature`. -/
theorem bhsTailSignature_def (P : ℕ) (w : ℕ → BHSAlphabet) :
    bhsTailSignature P w =
      @ite ℤ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
          bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = 1)
        (Classical.propDecidable _) 1
        (@ite ℤ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1)
          (Classical.propDecidable _) (-1) 0) := by rfl

private lemma measurableSet_bhsTailEvent (P : ℕ) (s : ℤ) :
    MeasurableSet {w : ℕ → BHSAlphabet | ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = s} := by
  have heq : {w : ℕ → BHSAlphabet | ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = s} =
      ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m), ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
        (fun w ↦ bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w)) ⁻¹' {s} := by
    ext w; simp
  rw [heq]
  exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_bhsOpenSignAt P k).comp
        ((TauCeti.Probability.measurable_shift (α := BHSAlphabet)).iterate m))
        (measurableSet_singleton s)

/-- Measurability of `bhsTailSignature P`. -/
theorem measurable_bhsTailSignature (P : ℕ) : Measurable (bhsTailSignature P) := by
  classical
  have heq : bhsTailSignature P = fun w ↦
      if w ∈ {w | ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
          bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = 1} then (1 : ℤ)
      else if w ∈ {w | ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
          bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1} then -1
      else 0 := funext fun w ↦ bhsTailSignature_def P w
  rw [heq]
  exact Measurable.ite (measurableSet_bhsTailEvent P 1) measurable_const
    (Measurable.ite (measurableSet_bhsTailEvent P (-1)) measurable_const measurable_const)

private lemma bhsTailEvent_shift_iff (P : ℕ) (s : ℤ) (w : ℕ → BHSAlphabet) :
    (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m]
        (TauCeti.Probability.shift BHSAlphabet w)) = s) ↔
    (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = s) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, fun m hm ↦ ?_⟩
    obtain ⟨N, hN⟩ := hM (m - 1) (by omega)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsh := hN k hk
    rwa [← Function.iterate_succ_apply (TauCeti.Probability.shift BHSAlphabet) (m - 1) w,
      show (m - 1).succ = m by omega] at hsh
  · rintro ⟨M, hM⟩
    refine ⟨M, fun m hm ↦ ?_⟩
    obtain ⟨N, hN⟩ := hM (m + 1) (by omega)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [← Function.iterate_succ_apply (TauCeti.Probability.shift BHSAlphabet) m w]
    exact hN k hk

/-- Shift-invariance of `bhsTailSignature P`. -/
theorem bhsTailSignature_shift (P : ℕ) (w : ℕ → BHSAlphabet) :
    bhsTailSignature P (TauCeti.Probability.shift BHSAlphabet w) = bhsTailSignature P w := by
  classical
  simp only [bhsTailSignature_def, bhsTailEvent_shift_iff]

private lemma shift_iterate_bhsInvM (m : ℕ) (w : ℕ → BHSAlphabet) :
    (TauCeti.Probability.shift BHSAlphabet)^[m] (bhsInvM w) =
      bhsInvM ((TauCeti.Probability.shift BHSAlphabet)^[m] w) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show TauCeti.Probability.shift BHSAlphabet (bhsInvM w) =
        bhsInvM (TauCeti.Probability.shift BHSAlphabet w) from
          (congrFun bhsInvM_comp_shift w).symm, ih]

/-- Spin-flip antisymmetry of `bhsTailSignature P` under `bhsInvM`. -/
theorem bhsTailSignature_bhsInvM (P : ℕ) (w : ℕ → BHSAlphabet) :
    bhsTailSignature P (bhsInvM w) = -bhsTailSignature P w := by
  classical
  have heq : ∀ s : ℤ,
      (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] (bhsInvM w)) = s) ↔
      (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -s) := fun s ↦ by
    simp only [shift_iterate_bhsInvM, bhsOpenSignAt_bhsInvM]
    constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun m hm ↦ ?_⟩ <;>
      obtain ⟨N, hN⟩ := hM m hm <;> refine ⟨N, fun k hk ↦ ?_⟩ <;> have := hN k hk <;> omega
  have hdisj :
      ¬ ((∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = 1) ∧
          (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1)) := by
    rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    obtain ⟨N₁, hN₁⟩ := hM₁ (max M₁ M₂) (le_max_left _ _)
    obtain ⟨N₂, hN₂⟩ := hM₂ (max M₁ M₂) (le_max_right _ _)
    have := hN₁ (max N₁ N₂) (le_max_left _ _); have := hN₂ (max N₁ N₂) (le_max_right _ _); omega
  simp only [bhsTailSignature_def, heq 1, heq (-1), neg_neg]
  by_cases h1 : ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
      bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = 1
  · have h2 : ¬ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1) :=
      fun h2 ↦ hdisj ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] w) = -1 <;> simp [h1, h2]

private lemma bhsOpenSignAt_shift_twoSidedBackwardProj {P k m : ℕ} {z : ℤ → BHSAlphabet}
    (hO : (bhsO P k (fun i ↦ (z i).1)).Nonempty)
    (hlt : ∀ t ∈ bhsO P k (fun i ↦ (z i).1), t < -(m : ℤ)) :
    bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m] (twoSidedBackwardProj z)) =
      majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) := by
  let y : ℤ → Bool := fun i ↦ (z i).1
  let y' : ℤ → Bool := fun i ↦ y (i + (-(m : ℤ)))
  let w := (TauCeti.Probability.shift BHSAlphabet)^[m] (twoSidedBackwardProj z)
  obtain ⟨t₀, ht₀⟩ := hO
  change t₀ ∈ bhsO P k y at ht₀
  rw [bhsO_def] at ht₀
  cases hs : bhsLastMark P (k + 1) y 0 with
  | none => simp [hs] at ht₀
  | some s =>
    simp only [hs] at ht₀
    split_ifs at ht₀ with hcond
    · have hbeg := bhsHasValidBeginning_iff.mp hcond.1
      have hOeq : bhsO P k y = Finset.Ioc s (bhsBegEnd P (k + 1) y s) := by
        rw [bhsO_def, hs]; simp only [hcond.1, hcond.2, and_self, ite_true]
      have hCeq : bhsC P k y = bhsOpening P (k + 1) y s := by
        rw [bhsC_def, hs]; simp only [hcond.1, hcond.2, and_self, ite_true]
      have hs_lt := (bhsBegEnd_bounds hbeg.2).1
      have hbegEnd_lt_m : bhsBegEnd P (k + 1) y s < -(m : ℤ) :=
        hlt _ (hOeq.symm ▸ Finset.mem_Ioc.mpr ⟨hs_lt, le_rfl⟩)
      have h0_le_R := le_bhsBlockEnd_of_bhsLastMark hs
      have hlast_m : bhsLastMark P (k + 1) y (-(m : ℤ)) = some s :=
        (bhsLastMark_eq_some_iff_mem_Ioc_blockEnd hbeg.1).mpr ⟨by omega, by omega⟩
      have hlast_y' : bhsLastMark P (k + 1) y' 0 = some (s + (m : ℤ)) := by
        simpa [y', hlast_m, sub_neg_eq_add] using bhsLastMark_shift P (k + 1) y (-(m : ℤ)) 0
      have hbeg_y' : bhsHasValidBeginning P (k + 1) y' (s + (m : ℤ)) :=
        (bhsHasValidBeginning_shift P (k + 1) y (-(m : ℤ)) (s + (m : ℤ))).mpr
          (by simpa [add_neg_cancel_right] using hcond.1)
      have hbegEnd_y' : bhsBegEnd P (k + 1) y' (s + (m : ℤ)) < 0 := by
        have heq : bhsBegEnd P (k + 1) y' (s + (m : ℤ)) = bhsBegEnd P (k + 1) y s + (m : ℤ) := by
          simpa [y', sub_neg_eq_add] using bhsBegEnd_shift P (k + 1) y (-(m : ℤ)) (s + (m : ℤ))
        omega
      have hC_y' : bhsC P k y' = (bhsC P k y).image (· + (m : ℤ)) := by
        rw [bhsC_def, hlast_y']; simp only [hbeg_y', hbegEnd_y', and_self, ite_true, hCeq]
        simpa [y', sub_neg_eq_add] using bhsOpening_shift P (k + 1) y (-(m : ℤ)) (s + (m : ℤ))
      have hyw_eq : ∀ t ∈ Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1),
          bhsYOfBack w t = y' t := fun t ht ↦ by
        rw [Finset.mem_Icc] at ht; rw [bhsYOfBack_neg w (by omega)]
        dsimp only [w, y', y]; rw [shift_iterate_apply, twoSidedBackwardProj_apply]; congr 2; omega
      have hCw : bhsC P k (bhsYOfBack w) = (bhsC P k y).image (· + (m : ℤ)) :=
        (bhsC_congr_Icc P k hyw_eq).trans hC_y'
      rw [bhsOpenSignAt_def]
      change majoritySign (fun i ↦ (w (-i).toNat).2) (bhsC P k (bhsYOfBack w)) =
        majoritySign (fun i ↦ (z i).2) (bhsC P k y)
      rw [hCw, majoritySign_def, majoritySign_def]; congr 1
      rw [spinSum_def, spinSum_def, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ bhsBegEnd P (k + 1) y s := by
        rw [hCeq] at ht; exact (Finset.mem_Ioc.mp (bhsOpening_subset_Ioc hbeg.2 ht)).2
      have hcoord : (w (-(t + (m : ℤ))).toNat).2 = (z t).2 := by
        dsimp only [w]
        rw [shift_iterate_apply, twoSidedBackwardProj_apply,
          show -(((-(t + (m : ℤ))).toNat + m : ℕ) : ℤ) = t by omega]
      simp only [hcoord]
    · simp at ht₀

private lemma measurableSet_bhsO_nonempty_lt (P k m : ℕ) :
    MeasurableSet {y : ℤ → Bool | (bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ)} := by
  let F := Finset.Icc (-(bhsLookback P (k + 1) : ℤ)) (-1)
  let π : (ℤ → Bool) → (F → Bool) := fun y t ↦ y t.val
  let S : Set (ℤ → Bool) :=
    {y : ℤ → Bool | (bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ)}
  have hdep : ∀ y₁ y₂ : ℤ → Bool, π y₁ = π y₂ → (y₁ ∈ S ↔ y₂ ∈ S) := fun y₁ y₂ hπ ↦ by
    have hO := bhsO_congr_Icc P k fun t ht ↦ congrFun hπ ⟨t, ht⟩
    simp only [S, mem_ofPred_eq, hO]
  have hEq : S = π ⁻¹' (π '' S) := by
    ext y; exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨y', hy', heq⟩ ↦ (hdep y' y heq).mp hy'⟩
  change MeasurableSet S; rw [hEq]
  exact (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val)
    (Set.toFinite (π '' S)).measurableSet

/-- For `32 ≤ P`, assuming summable nesting-failure and shift-clearance probabilities under fair
i.i.d. Bernoulli coin flips on `ℤ`, `bhsTailSignature P` satisfies `IsBHSTailSignature` for the
hierarchical BHS rule `(bhsRuleS P, bhsRuleXi P)`. -/
theorem isBHSTailSignature_bhsRule {P : ℕ} (hP : 32 ≤ P)
    (hNested : ∑' k : ℕ,
      ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | ¬ bhsNested P k y} ≠ ⊤)
    (hShift : ∀ m : ℕ, ∑' k : ℕ,
      ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
        {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ))} ≠ ⊤) :
    IsBHSTailSignature (bhsTransitionFun (bhsRuleS P) (bhsRuleXi P))
      (isBHSRule_bhsRule (by omega)).isDoeblinFunction (bhsC P) (bhsTailSignature P) := by
  have hP3 : 3 ≤ P := by omega
  let hrule := isBHSRule_bhsRule hP3
  let g := bhsTransitionFun (bhsRuleS P) (bhsRuleXi P)
  let hg := hrule.isDoeblinFunction
  refine ⟨measurable_bhsTailSignature P, bhsTailSignature_shift P,
    bhsTailSignature_bhsInvM P, fun μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.1
  let ν := twoSidedGChainLaw g hg μ
  have hmarg : ν.map (fun z i ↦ (z i).1) = ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam :=
    map_fst_twoSidedGChainLaw_eq_bernoulliHomMeasure hrule hμ
  have hback : ν.map twoSidedBackwardProj = μ :=
    map_twoSidedBackwardProj_twoSidedGChainLaw g hg μ
  have hae_nest : ∀ᵐ z ∂ν, ∀ᶠ k in atTop, bhsNested P k (fun i ↦ (z i).1) := by
    have hsum : ∑' k : ℕ, ν {z : ℤ → BHSAlphabet | ¬ bhsNested P k (fun i ↦ (z i).1)} ≠ ⊤ := by
      have heq : ∀ k, ν {z : ℤ → BHSAlphabet | ¬ bhsNested P k (fun i ↦ (z i).1)} =
          ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
            {y : ℤ → Bool | ¬ bhsNested P k y} := fun k ↦ by
        rw [← hmarg]
        change ν ((fun z i ↦ (z i).1) ⁻¹' {y : ℤ → Bool | bhsNested P k y}ᶜ) =
          (ν.map (fun z i ↦ (z i).1)) {y : ℤ → Bool | bhsNested P k y}ᶜ
        exact (Measure.map_apply (measurable_proj_fst ℤ) (measurableSet_bhsNested P k).compl).symm
      simp_rw [heq]; exact hNested
    exact (MeasureTheory.ae_eventually_notMem hsum).mono fun z hz ↦
      hz.mono fun k hk ↦ not_not.mp hk
  have hae_flip : ∀ᵐ z ∂ν, ∀ᶠ k in atTop,
      ¬ (bhsNested P k (fun i ↦ (z i).1) ∧
        majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) ≠
          majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1))) := by
    have hsum_real : Summable (fun k : ℕ ↦
        Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * (bhsBias P (k + 2)) ^ 2))) :=
      (summable_nat_add_iff 1).mpr (summable_bhsHoeffding_error hP)
    have hsum_enn : ∑' k : ℕ,
        ENNReal.ofReal (Real.exp (-((bhsOpenCard P (k + 1) : ℝ) * (bhsBias P (k + 2)) ^ 2))) ≠
          ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (Real.exp_pos _).le) hsum_real]
      exact ENNReal.ofReal_ne_top
    have hsum_le : ∑' k : ℕ,
        ν {z : ℤ → BHSAlphabet | bhsNested P k (fun i ↦ (z i).1) ∧
          majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) ≠
            majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1))} ≠ ⊤ :=
      ne_top_of_le_ne_top hsum_enn
        (tsum_le_tsum (fun k ↦ twoSidedGChainLaw_bhsNested_majoritySign_ne_le hP3 hμ k))
    exact (MeasureTheory.ae_eventually_notMem hsum_le).mono fun z hz ↦ hz
  have hae_shift : ∀ᵐ z ∂ν, ∀ m : ℕ, ∀ᶠ k in atTop,
      (bhsO P k (fun i ↦ (z i).1)).Nonempty ∧
        ∀ t ∈ bhsO P k (fun i ↦ (z i).1), t < -(m : ℤ) := by
    rw [ae_all_iff]; intro m
    have hsum : ∑' k : ℕ, ν {z : ℤ → BHSAlphabet |
        ¬ ((bhsO P k (fun i ↦ (z i).1)).Nonempty ∧
          ∀ t ∈ bhsO P k (fun i ↦ (z i).1), t < -(m : ℤ))} ≠ ⊤ := by
      have heq : ∀ k, ν {z : ℤ → BHSAlphabet |
          ¬ ((bhsO P k (fun i ↦ (z i).1)).Nonempty ∧
            ∀ t ∈ bhsO P k (fun i ↦ (z i).1), t < -(m : ℤ))} =
          ProbabilityTheory.bernoulliHomMeasure ℤ fairCoinParam
            {y : ℤ → Bool | ¬ ((bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ))} :=
        fun k ↦ by
          rw [← hmarg]
          change ν ((fun z i ↦ (z i).1) ⁻¹'
              {y : ℤ → Bool | (bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ)}ᶜ) =
            (ν.map (fun z i ↦ (z i).1))
              {y : ℤ → Bool | (bhsO P k y).Nonempty ∧ ∀ t ∈ bhsO P k y, t < -(m : ℤ)}ᶜ
          exact (Measure.map_apply (measurable_proj_fst ℤ)
            (measurableSet_bhsO_nonempty_lt P k m).compl).symm
      simp_rw [heq]; exact hShift m
    exact (MeasureTheory.ae_eventually_notMem hsum).mono fun z hz ↦
      hz.mono fun k hk ↦ not_not.mp hk
  have hae_both : ∀ᵐ z ∂ν,
      (bhsTailSignature P (twoSidedBackwardProj z) = 1 ∨
        bhsTailSignature P (twoSidedBackwardProj z) = -1) ∧
      Tendsto (fun k : ℕ ↦ majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)))
        atTop (𝓝 (bhsTailSignature P (twoSidedBackwardProj z))) := by
    filter_upwards [hae_nest, hae_flip, hae_shift] with z hnest hflip hsh
    classical
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hnest
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp hflip
    let K := max K₁ K₂
    have hconst : ∀ k ≥ K,
        majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) =
          majoritySign (fun i ↦ (z i).2) (bhsC P K (fun i ↦ (z i).1)) := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hn := hK₁ k (le_trans (le_max_left K₁ K₂) hk)
        have hf := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
        have heq : majoritySign (fun i ↦ (z i).2) (bhsC P k (fun i ↦ (z i).1)) =
            majoritySign (fun i ↦ (z i).2) (bhsC P (k + 1) (fun i ↦ (z i).1)) := by
          by_contra hne; exact hf ⟨hn, hne⟩
        exact heq.symm.trans ih
    let s := majoritySign (fun i ↦ (z i).2) (bhsC P K (fun i ↦ (z i).1))
    have hcardK := (bhsNested_imp_opening_purity (by omega) (hK₁ K (le_max_left _ _))).1
    have hs_pm : s = 1 ∨ s = -1 :=
      majoritySign_mem_of_odd _ (hcardK.symm ▸ odd_bhsOpenCard (by omega) (K + 1))
    have hshift_const : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
        bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m]
          (twoSidedBackwardProj z)) = s := fun m ↦ by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsh m)
      refine ⟨max K N₀, fun k hk ↦ ?_⟩
      obtain ⟨hO, hlt⟩ := hN₀ k (le_trans (le_max_right K N₀) hk)
      rw [bhsOpenSignAt_shift_twoSidedBackwardProj hO hlt,
        hconst k (le_trans (le_max_left K N₀) hk)]
    have hsig_eq : bhsTailSignature P (twoSidedBackwardProj z) = s := by
      rw [bhsTailSignature_def]
      rcases hs_pm with hs1 | hs1
      · have h1 : ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m]
              (twoSidedBackwardProj z)) = 1 := ⟨0, fun m _ ↦ by simpa [hs1] using hshift_const m⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), hs1]
      · have hnot1 : ¬ (∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m]
              (twoSidedBackwardProj z)) = 1) := by
          rintro ⟨M, hM⟩
          obtain ⟨N₁, hN₁⟩ := hM M le_rfl
          obtain ⟨N₂, hN₂⟩ := hshift_const M
          have := hN₁ (max N₁ N₂) (le_max_left _ _); have := hN₂ (max N₁ N₂) (le_max_right _ _)
          omega
        have h2 : ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ k ≥ N,
            bhsOpenSignAt P k ((TauCeti.Probability.shift BHSAlphabet)^[m]
              (twoSidedBackwardProj z)) = -1 := ⟨0, fun m _ ↦ by simpa [hs1] using hshift_const m⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hs1]
    rw [hsig_eq]
    exact ⟨hs_pm, tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ hconst k hk⟩
  refine ⟨?_, hae_both.mono fun _ h ↦ h.2⟩
  have hmeas_pm : MeasurableSet
      {w : ℕ → BHSAlphabet | bhsTailSignature P w = 1 ∨ bhsTailSignature P w = -1} :=
    ((measurable_bhsTailSignature P) (measurableSet_singleton 1)).union
      ((measurable_bhsTailSignature P) (measurableSet_singleton (-1)))
  rw [← hback, ae_map_iff measurable_twoSidedBackwardProj.aemeasurable hmeas_pm]
  exact hae_both.mono fun _ h ↦ h.1

end SymbolicDynamics.FullShift
