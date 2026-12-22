module

public import Mathlib.Dynamics.HittingTime
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Discrete Phase-Type Distributions: Mass Sequence, Measure, and Absorbing Markov Chain

Core matrix-analytic and Markov-chain theory of discrete phase-type distributions
$\mathrm{PH}(p, P)$ on a finite state space `ι` with sub-probability initial row vector
`p : ι → ℝ` and row-substochastic transition matrix `P : Matrix ι ι ℝ`.

## Main declarations

* `ProbabilityTheory.discretePhaseTypeProb`, `ProbabilityTheory.discretePhaseTypeProb_nonneg`,
  `ProbabilityTheory.sum_range_discretePhaseTypeProb_succ`,
  `ProbabilityTheory.hasSum_discretePhaseTypeProb_succ`,
  `ProbabilityTheory.hasSum_discretePhaseTypeProb`,
  `ProbabilityTheory.hasSum_discretePhaseTypeProb_tail`: probability mass sequence, telescoping
  partial sums, nonnegativity, and Neumann normalization when `P.perronRoot < 1`.
* `ProbabilityTheory.discretePhaseTypePMF`, `ProbabilityTheory.discretePhaseTypeMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_discretePhaseTypeMeasure`,
  `ProbabilityTheory.discretePhaseTypeMeasure_real_Ioi`: PMF and discrete probability measure
  on `ℕ` together with the survival probability formula `μ.real (Set.Ioi n) = (p ᵥ* P ^ n) ⬝ᵥ 1`.
* `ProbabilityTheory.phaseTypeInitPMF`, `ProbabilityTheory.absorbingTransitionMatrix`,
  `ProbabilityTheory.coe_absorbingTransitionMatrix_pow_some_some`,
  `ProbabilityTheory.coe_absorbingTransitionMatrix_pow_some_none`,
  `ProbabilityTheory.absorbingTransitionMatrix_pow_none_some`,
  `ProbabilityTheory.absorbingTransitionMatrix_pow_none_none`: augmented initial PMF and
  absorbing row-stochastic transition matrix on `Option ι`.
* `ProbabilityTheory.markovChainLaw_hittingAfter_le_real`,
  `ProbabilityTheory.markovChainLaw_hittingAfter_eq_natCast`,
  `ProbabilityTheory.ae_hittingAfter_ne_top_markovChainLaw`,
  `ProbabilityTheory.map_toNat_hittingAfter_markovChainLaw`,
  `ProbabilityTheory.hasLaw_toNat_hittingAfter_markovChainLaw`: exact pathwise realization of
  $\mathrm{PH}(p, P)$ as the absorption hitting time of the canonical Markov chain on `Option ι`.

## References

* Ludwig Frank, *Moment Generating Stirling Numbers of the first kind and Applications*,
  arXiv:2310.12607 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Probability mass sequence, survival tail, PMF, and measure -/

section BasicPMF

private lemma ennreal_hasSum_ofReal {f : ℕ → ℝ} {a : ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : HasSum f a) :
    HasSum (fun n ↦ ENNReal.ofReal (f n)) (ENNReal.ofReal a) :=
  CompleteLattice.summable.hasSum_iff.mpr <|
    (ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable).symm.trans (congrArg ENNReal.ofReal hf.tsum_eq)

section FintypeOnly
variable {ι : Type*} [Fintype ι]

private lemma hasSum_bilinear_of_hasSum_matrix {f : ℕ → Matrix ι ι ℝ} {S : Matrix ι ι ℝ}
    (hf : HasSum f S) (u v : ι → ℝ) :
    HasSum (fun k ↦ (u ᵥ* f k) ⬝ᵥ v) ((u ᵥ* S) ⬝ᵥ v) := by
  have hsum := hasSum_sum (s := (univ : Finset ι)) fun i _ ↦
    hasSum_sum (s := (univ : Finset ι)) fun j _ ↦
      (((Pi.hasSum.mp (Pi.hasSum.mp hf i) j).mul_right (v j)).mul_left (u i))
  have heq : ∀ X : Matrix ι ι ℝ, (u ᵥ* X) ⬝ᵥ v = ∑ i, ∑ j, u i * (X i j * v j) := fun X ↦ by
    simp only [dotProduct, Matrix.vecMul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
  simpa only [← heq] using hsum

end FintypeOnly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability mass sequence of the discrete phase-type distribution associated with initial row
vector `p : ι → ℝ` and transient transition matrix `P : Matrix ι ι ℝ`. -/
def discretePhaseTypeProb (p : ι → ℝ) (P : Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => 1 - ∑ i, p i
  | n + 1 => (p ᵥ* P ^ n) ⬝ᵥ ((1 - P) *ᵥ 1)

/-- Unfolding formula for `ProbabilityTheory.discretePhaseTypeProb`. -/
theorem discretePhaseTypeProb_def (p : ι → ℝ) (P : Matrix ι ι ℝ) (n : ℕ) :
    discretePhaseTypeProb p P n =
      match n with | 0 => 1 - ∑ i, p i | m + 1 => (p ᵥ* P ^ m) ⬝ᵥ ((1 - P) *ᵥ 1) := by
  cases n <;> rfl

/-- Zero-step probability mass `discretePhaseTypeProb p P 0 = 1 - ∑ i, p i`. -/
@[simp, grind =]
theorem discretePhaseTypeProb_zero (p : ι → ℝ) (P : Matrix ι ι ℝ) :
    discretePhaseTypeProb p P 0 = 1 - ∑ i, p i := by rfl

/-- Positive-step probability mass `discretePhaseTypeProb p P (n + 1)`. -/
@[simp, grind =]
theorem discretePhaseTypeProb_succ (p : ι → ℝ) (P : Matrix ι ι ℝ) (n : ℕ) :
    discretePhaseTypeProb p P (n + 1) = (p ᵥ* P ^ n) ⬝ᵥ ((1 - P) *ᵥ 1) := by rfl

private lemma dotProduct_one_sub_mulVec_one (x : ι → ℝ) (P : Matrix ι ι ℝ) :
    x ⬝ᵥ ((1 - P) *ᵥ 1) = x ⬝ᵥ 1 - (x ᵥ* P) ⬝ᵥ 1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec]

/-- Telescoping partial-sum identity `∑ k ∈ range (n + 1), p_X(k) = 1 - (p ᵥ* P ^ n) ⬝ᵥ 1`. -/
theorem sum_range_discretePhaseTypeProb_succ (p : ι → ℝ) (P : Matrix ι ι ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), discretePhaseTypeProb p P k = 1 - (p ᵥ* P ^ n) ⬝ᵥ 1 := by
  induction n with
  | zero => simp [dotProduct]
  | succ n ih =>
    rw [sum_range_succ, ih, discretePhaseTypeProb_succ, dotProduct_one_sub_mulVec_one,
      Matrix.vecMul_vecMul, ← pow_succ]
    ring

/-- Nonnegativity of `discretePhaseTypeProb p P n` when `p` is a sub-probability vector and `P` is
row-substochastic. -/
theorem discretePhaseTypeProb_nonneg {p : ι → ℝ} {P : Matrix ι ι ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic) (n : ℕ) :
    0 ≤ discretePhaseTypeProb p P n := by
  cases n with
  | zero => rw [discretePhaseTypeProb_zero]; linarith
  | succ m =>
    rw [discretePhaseTypeProb_succ]
    refine sum_nonneg fun j _ ↦ mul_nonneg
      (sum_nonneg fun i _ ↦ mul_nonneg (hp0 i) ((hP.pow m).nonneg i j)) ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply]
    have hrow : (P *ᵥ (1 : ι → ℝ)) j = ∑ l, P j l := by simp [Matrix.mulVec, dotProduct]
    linarith [hP.rowSum_le_one j]

private lemma inv_one_sub_mul_self_of_perronRoot_lt_one {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) : (1 - P)⁻¹ * (1 - P) = 1 :=
  (1 - P).nonsing_inv_mul ((1 - P).isUnit_iff_isUnit_det.mp
    (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ))

/-- When `P.perronRoot < 1`, `∑' m, discretePhaseTypeProb p P (m + 1) = ∑ i, p i`. -/
theorem hasSum_discretePhaseTypeProb_succ (p : ι → ℝ) {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1) :
    HasSum (fun m : ℕ ↦ discretePhaseTypeProb p P (m + 1)) (∑ i, p i) := by
  have hlin := hasSum_bilinear_of_hasSum_matrix
    (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) p ((1 - P) *ᵥ 1)
  have hrhs : (p ᵥ* (1 - P)⁻¹) ⬝ᵥ ((1 - P) *ᵥ (1 : ι → ℝ)) = ∑ i, p i := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      inv_one_sub_mul_self_of_perronRoot_lt_one hρ, Matrix.one_mulVec]
    simp [dotProduct]
  simpa only [discretePhaseTypeProb_succ, hrhs] using hlin

/-- Normalization of `discretePhaseTypeProb`: whenever `P.perronRoot < 1`,
`HasSum (discretePhaseTypeProb p P) 1`. -/
theorem hasSum_discretePhaseTypeProb (p : ι → ℝ) {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1) :
    HasSum (discretePhaseTypeProb p P) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, discretePhaseTypeProb_zero]
  convert hasSum_discretePhaseTypeProb_succ p hρ using 1
  ring

/-- Tail series `∑' k, discretePhaseTypeProb p P (n + 1 + k) = (p ᵥ* P ^ n) ⬝ᵥ 1`. -/
theorem hasSum_discretePhaseTypeProb_tail (p : ι → ℝ) {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1)
    (n : ℕ) : HasSum (fun k : ℕ ↦ discretePhaseTypeProb p P (n + 1 + k)) ((p ᵥ* P ^ n) ⬝ᵥ 1) := by
  have h := hasSum_discretePhaseTypeProb_succ (p ᵥ* P ^ n) hρ
  rw [show ∑ i, (p ᵥ* P ^ n) i = (p ᵥ* P ^ n) ⬝ᵥ 1 by simp [dotProduct]] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [discretePhaseTypeProb_succ, Matrix.vecMul_vecMul, ← pow_add]
  rw [show n + 1 + k = (n + k) + 1 by omega, discretePhaseTypeProb_succ]

section LawAPI

variable (p : ι → ℝ) (P : Matrix ι ι ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1)
  (hP : P.IsRowSubstochastic) (hρ : P.perronRoot < 1)

/-- Probability mass function on `ℕ` of the discrete phase-type distribution $\mathrm{PH}(p, P)$. -/
noncomputable def discretePhaseTypePMF : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (discretePhaseTypeProb p P n), by
    simpa only [ENNReal.ofReal_one] using ennreal_hasSum_ofReal
      (discretePhaseTypeProb_nonneg hp0 hp1 hP) (hasSum_discretePhaseTypeProb p hρ)⟩

/-- Unfolding formula for `ProbabilityTheory.discretePhaseTypePMF`. -/
theorem discretePhaseTypePMF_def (n : ℕ) :
    discretePhaseTypePMF p P hp0 hp1 hP hρ n = ENNReal.ofReal (discretePhaseTypeProb p P n) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.discretePhaseTypePMF`. -/
@[simp, grind =]
theorem discretePhaseTypePMF_apply (n : ℕ) :
    discretePhaseTypePMF p P hp0 hp1 hP hρ n = ENNReal.ofReal (discretePhaseTypeProb p P n) := by
  rfl

/-- Discrete probability measure on `ℕ` of the phase-type distribution $\mathrm{PH}(p, P)$. -/
noncomputable def discretePhaseTypeMeasure : Measure ℕ :=
  (discretePhaseTypePMF p P hp0 hp1 hP hρ).toMeasure

/-- Unfolding formula for `ProbabilityTheory.discretePhaseTypeMeasure`. -/
theorem discretePhaseTypeMeasure_def :
    discretePhaseTypeMeasure p P hp0 hp1 hP hρ =
      (discretePhaseTypePMF p P hp0 hp1 hP hρ).toMeasure := by rfl

/-- `discretePhaseTypeMeasure p P hp0 hp1 hP hρ` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_discretePhaseTypeMeasure :
    IsProbabilityMeasure (discretePhaseTypeMeasure p P hp0 hp1 hP hρ) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton `ENNReal` measure of `{n}` under `discretePhaseTypeMeasure`. -/
@[simp, grind =]
theorem discretePhaseTypeMeasure_singleton (n : ℕ) :
    discretePhaseTypeMeasure p P hp0 hp1 hP hρ {n} =
      ENNReal.ofReal (discretePhaseTypeProb p P n) := by
  rw [discretePhaseTypeMeasure_def, PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n),
    discretePhaseTypePMF_apply]

/-- Singleton real measure of `{n}` under `discretePhaseTypeMeasure`. -/
@[simp, grind =]
theorem discretePhaseTypeMeasure_real_singleton (n : ℕ) :
    (discretePhaseTypeMeasure p P hp0 hp1 hP hρ).real {n} = discretePhaseTypeProb p P n := by
  rw [measureReal_def, discretePhaseTypeMeasure_singleton,
    ENNReal.toReal_ofReal (discretePhaseTypeProb_nonneg hp0 hp1 hP n)]

/-- Survival probability `μ.real (Set.Ioi n) = (p ᵥ* P ^ n) ⬝ᵥ 1` for every `n : ℕ`. -/
theorem discretePhaseTypeMeasure_real_Ioi (n : ℕ) :
    (discretePhaseTypeMeasure p P hp0 hp1 hP hρ).real (Set.Ioi n) = (p ᵥ* P ^ n) ⬝ᵥ 1 := by
  let μ := discretePhaseTypeMeasure p P hp0 hp1 hP hρ
  have hprob : μ.real (Set.Ioi n) = 1 - μ.real (range (n + 1) : Set ℕ) := by
    have h1 := probReal_compl_eq_one_sub (μ := μ) (MeasurableSet.of_discrete (s := Set.Ioi n))
    rw [show (Set.Ioi n)ᶜ = (range (n + 1) : Set ℕ) by ext k; simp] at h1
    linarith
  have hfin : μ.real (range (n + 1) : Set ℕ) =
      ∑ k ∈ range (n + 1), discretePhaseTypeProb p P k := by
    dsimp only [μ]
    rw [measureReal_def, discretePhaseTypeMeasure_def, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun k _ ↦ PMF.apply_ne_top _ k)]
    exact sum_congr rfl fun k _ ↦ by
      rw [discretePhaseTypePMF_apply,
        ENNReal.toReal_ofReal (discretePhaseTypeProb_nonneg hp0 hp1 hP k)]
  rw [hprob, hfin, sum_range_discretePhaseTypeProb_succ]
  ring

end LawAPI

end BasicPMF

/-! ### 2. Absorbing Markov chain realization on `Option ι` -/

section AbsorbingMarkovChain

section InitPMF

variable {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1)

/-- Augmented initial probability mass function on `Option ι` assigning mass `p i` to `some i` and
the residual defect `1 - ∑ i, p i` to the absorbing state `none`. -/
noncomputable def phaseTypeInitPMF : PMF (Option ι) :=
  PMF.ofFintype
    (fun | some i => ENNReal.ofReal (p i) | none => ENNReal.ofReal (1 - ∑ i, p i)) (by
      rw [Fintype.sum_option, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) (sum_nonneg fun i _ ↦ hp0 i)]
      simp)

/-- Unfolding formula for `ProbabilityTheory.phaseTypeInitPMF`. -/
theorem phaseTypeInitPMF_def (a : Option ι) :
    phaseTypeInitPMF p hp0 hp1 a =
      match a with | some i => ENNReal.ofReal (p i) | none => ENNReal.ofReal (1 - ∑ i, p i) := by
  cases a <;> rfl

/-- Evaluation of `phaseTypeInitPMF` at a transient state `some i`. -/
@[simp, grind =]
theorem phaseTypeInitPMF_apply_some (i : ι) :
    phaseTypeInitPMF p hp0 hp1 (some i) = ENNReal.ofReal (p i) := by rfl

/-- Evaluation of `phaseTypeInitPMF` at the absorbing cemetery state `none`. -/
@[simp, grind =]
theorem phaseTypeInitPMF_apply_none :
    phaseTypeInitPMF p hp0 hp1 none = ENNReal.ofReal (1 - ∑ i, p i) := by rfl

end InitPMF

section TransitionMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (hP : P.IsRowSubstochastic)

/-- Augmented row-stochastic transition matrix on `Option ι` adjoining the absorbing cemetery state
`none` to the row-substochastic matrix `P` on `ι`. -/
noncomputable def absorbingTransitionMatrix : Matrix.rowStochastic ℝ≥0 (Option ι) :=
  ⟨fun | some i, some j => Real.toNNReal (P i j)
       | some i, none => Real.toNNReal (1 - ∑ l, P i l)
       | none, some _ => 0
       | none, none => 1,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun a ↦ by
      cases a with
      | none => rw [Fintype.sum_option]; simp
      | some i =>
        rw [Fintype.sum_option]; apply NNReal.coe_injective; push_cast
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hP.rowSum_le_one i)),
          sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hP.nonneg i j)]
        ring⟩⟩

/-- Unfolding formula for `ProbabilityTheory.absorbingTransitionMatrix`. -/
theorem absorbingTransitionMatrix_def (a b : Option ι) :
    (absorbingTransitionMatrix P hP).val a b = match a, b with
      | some i, some j => Real.toNNReal (P i j)
      | some i, none => Real.toNNReal (1 - ∑ l, P i l)
      | none, some _ => 0
      | none, none => 1 := by
  cases a <;> cases b <;> rfl

/-- Transient-to-transient entry `(some i, some j)` of `absorbingTransitionMatrix`. -/
@[simp, grind =]
theorem absorbingTransitionMatrix_val_some_some (i j : ι) :
    (absorbingTransitionMatrix P hP).val (some i) (some j) = Real.toNNReal (P i j) := by rfl

/-- Transient-to-absorbing exit entry `(some i, none)` of `absorbingTransitionMatrix`. -/
@[simp, grind =]
theorem absorbingTransitionMatrix_val_some_none (i : ι) :
    (absorbingTransitionMatrix P hP).val (some i) none = Real.toNNReal (1 - ∑ l, P i l) := by rfl

/-- Cemetery-to-transient entry `(none, some j)` of `absorbingTransitionMatrix`. -/
@[simp, grind =]
theorem absorbingTransitionMatrix_val_none_some (j : ι) :
    (absorbingTransitionMatrix P hP).val none (some j) = 0 := by rfl

/-- Cemetery self-loop entry `(none, none)` of `absorbingTransitionMatrix`. -/
@[simp, grind =]
theorem absorbingTransitionMatrix_val_none_none :
    (absorbingTransitionMatrix P hP).val none none = 1 := by rfl

/-- Real coercion of the transient `(some i, some j)` entry of `absorbingTransitionMatrix`. -/
theorem coe_absorbingTransitionMatrix_val_some_some (i j : ι) :
    ((absorbingTransitionMatrix P hP).val (some i) (some j) : ℝ) = P i j :=
  Real.coe_toNNReal _ (hP.nonneg i j)

/-- Real coercion of the exit `(some i, none)` entry of `absorbingTransitionMatrix`. -/
theorem coe_absorbingTransitionMatrix_val_some_none (i : ι) :
    ((absorbingTransitionMatrix P hP).val (some i) none : ℝ) = 1 - ∑ l, P i l :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (hP.rowSum_le_one i))

/-- From `none`, every power of `absorbingTransitionMatrix` assigns zero mass to `some j`. -/
theorem absorbingTransitionMatrix_pow_none_some (n : ℕ) (j : ι) :
    (absorbingTransitionMatrix P hP ^ n).val none (some j) = 0 := by
  induction n generalizing j with
  | zero => change (1 : Matrix (Option ι) (Option ι) ℝ≥0) none (some j) = 0; simp
  | succ n ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_option]
    simp [ih]

/-- From `none`, every power of `absorbingTransitionMatrix` stays at `none` with probability `1`. -/
theorem absorbingTransitionMatrix_pow_none_none (n : ℕ) :
    (absorbingTransitionMatrix P hP ^ n).val none none = 1 := by
  induction n with
  | zero => change (1 : Matrix (Option ι) (Option ι) ℝ≥0) none none = 1; simp
  | succ n ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_option]
    simp [ih, absorbingTransitionMatrix_pow_none_some P hP n]

/-- On the transient block, the `n`-th power of `absorbingTransitionMatrix` agrees with `P ^ n`. -/
theorem coe_absorbingTransitionMatrix_pow_some_some (n : ℕ) (i j : ι) :
    (((absorbingTransitionMatrix P hP ^ n).val (some i) (some j)) : ℝ) = (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    change ((1 : Matrix (Option ι) (Option ι) ℝ≥0) (some i) (some j) : ℝ) = (1 : Matrix ι ι ℝ) i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ n ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_option, pow_succ,
      Matrix.mul_apply, NNReal.coe_add, NNReal.coe_mul, absorbingTransitionMatrix_val_none_some,
      NNReal.coe_zero, mul_zero, zero_add, NNReal.coe_sum]
    exact sum_congr rfl fun l _ ↦ by
      rw [NNReal.coe_mul, ih i l, coe_absorbingTransitionMatrix_val_some_some]

/-- The `n`-step absorption probability from `some i` to `none` equals `1 - ∑ j, (P ^ n) i j`. -/
theorem coe_absorbingTransitionMatrix_pow_some_none (n : ℕ) (i : ι) :
    (((absorbingTransitionMatrix P hP ^ n).val (some i) none) : ℝ) = 1 - ∑ j, (P ^ n) i j := by
  have hrow := Matrix.sum_row_of_mem_rowStochastic (absorbingTransitionMatrix P hP ^ n).property
    (some i)
  rw [Fintype.sum_option] at hrow
  have hreal : (((absorbingTransitionMatrix P hP ^ n).val (some i) none : ℝ)) +
      ∑ j : ι, (((absorbingTransitionMatrix P hP ^ n).val (some i) (some j) : ℝ)) = 1 := by
    rw [← NNReal.coe_sum, ← NNReal.coe_add, hrow, NNReal.coe_one]
  simp_rw [coe_absorbingTransitionMatrix_pow_some_some] at hreal
  linarith

end TransitionMatrix

section EscapeAndWithTopHelpers

private lemma withTop_natCast_eq_some (m : ℕ) : (m : WithTop ℕ) = WithTop.some m := by
  induction m with | zero => rfl | succ m ih => exact congrArg (· + 1) ih

private lemma toNat_withTop_eq_zero_iff (z : WithTop ℕ) :
    ENat.toNat z = 0 ↔ z = ((0 : ℕ) : WithTop ℕ) ∨ z = ⊤ := by
  cases z with
  | top => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  | coe r =>
    rw [withTop_natCast_eq_some 0]
    change r = 0 ↔ WithTop.some r = WithTop.some 0 ∨ WithTop.some r = ⊤
    simp

private lemma toNat_withTop_eq_succ_iff (z : WithTop ℕ) (m : ℕ) :
    ENat.toNat z = m + 1 ↔ z = ((m + 1 : ℕ) : WithTop ℕ) := by
  cases z with
  | top =>
    rw [withTop_natCast_eq_some]
    exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd h WithTop.top_ne_coe⟩
  | coe r => rw [withTop_natCast_eq_some]; exact WithTop.coe_inj.symm

private lemma hittingAfter_absorbing_le_natCast_iff {ι : Type*} (x : ℕ → Option ι) (m : ℕ) :
    Function.hittingAfter x {none} 0 ≤ (m : WithTop ℕ) ↔ ∃ j ≤ m, x j = none := by
  rw [withTop_natCast_eq_some, Function.hittingAfter_le_iff]; simp

private lemma hittingAfter_absorbing_eq_zero {ι : Type*} :
    {x : ℕ → Option ι | Function.hittingAfter x {none} 0 = ((0 : ℕ) : WithTop ℕ)} =
      {x | Function.hittingAfter x {none} 0 ≤ ((0 : ℕ) : WithTop ℕ)} := by
  ext x; exact ⟨le_of_eq, fun h ↦ le_antisymm h (Function.start_le_hittingAfter x {none} 0)⟩

private lemma hittingAfter_absorbing_eq_succ {ι : Type*} (m : ℕ) :
    {x : ℕ → Option ι | Function.hittingAfter x {none} 0 = ((m + 1 : ℕ) : WithTop ℕ)} =
      {x | Function.hittingAfter x {none} 0 ≤ ((m + 1 : ℕ) : WithTop ℕ)} \
        {x | Function.hittingAfter x {none} 0 ≤ (m : WithTop ℕ)} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, withTop_natCast_eq_some]
  cases hτ : Function.hittingAfter x {none} 0 with
  | top => exact ⟨fun h ↦ absurd h WithTop.top_ne_coe, fun ⟨h, _⟩ ↦ absurd h (by simp)⟩
  | coe k => simp only [WithTop.coe_inj, WithTop.coe_le_coe]; omega

private lemma exists_escape_step_of_hit_not_last {ι : Type*} {n : ℕ}
    {w : Fin (n + 1) → Option ι} (hhit : ∃ i : Fin (n + 1), w i = none)
    (hlast : w (Fin.last n) ≠ none) : ∃ r : Fin n, w r.castSucc = none ∧ w r.succ ≠ none := by
  by_contra! hall; obtain ⟨i₀, hi₀⟩ := hhit
  suffices ∀ d : ℕ, (hd : i₀.val + d ≤ n) → w ⟨i₀.val + d, Nat.lt_succ_of_le hd⟩ = none by
    have hfin : (⟨i₀.val + (n - i₀.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
        Fin.last n := by
      ext; simp; omega
    exact hlast (hfin ▸ this (n - i₀.val) (by omega))
  intro d hd; induction d with
  | zero => simpa using hi₀
  | succ d ih =>
    have hd' : i₀.val + d < n := by omega
    exact hall ⟨i₀.val + d, hd'⟩ (ih hd'.le)

end EscapeAndWithTopHelpers

section MeasurabilityOnly

private lemma measurableSet_hittingAfter_le_absorbing {ι : Type*} [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)] (m : ℕ) :
    MeasurableSet
      {x : ℕ → Option ι | Function.hittingAfter x {none} 0 ≤ (m : WithTop ℕ)} := by
  rw [show {x : ℕ → Option ι | Function.hittingAfter x {none} 0 ≤ (m : WithTop ℕ)} =
      ⋃ k ∈ range (m + 1), {x : ℕ → Option ι | x k = none} by
    ext x; simp [hittingAfter_absorbing_le_natCast_iff]]
  exact MeasurableSet.biUnion (range (m + 1)).countable_toSet fun k _ ↦
    (measurable_pi_apply (X := fun _ : ℕ ↦ Option ι) k) (measurableSet_singleton (none : Option ι))

private lemma measurable_toNat_hittingAfter_absorbing {ι : Type*} [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)] :
    Measurable (fun ω : ℕ → Option ι ↦ ENat.toNat (Function.hittingAfter ω {none} 0)) := by
  let τ : (ℕ → Option ι) → WithTop ℕ := fun x ↦ Function.hittingAfter x {none} 0
  have hτ : Measurable τ :=
    TauCeti.Probability.measurable_hittingAfter_coord (measurableSet_singleton (none : Option ι)) 0
  refine measurable_to_nat fun ω₀ ↦ ?_
  cases ENat.toNat (τ ω₀) with
  | zero =>
    rw [show (fun ω ↦ ENat.toNat (τ ω)) ⁻¹' {0} =
        {ω | τ ω = ((0 : ℕ) : WithTop ℕ)} ∪ {ω | τ ω = ⊤} by
      ext ω; simp [toNat_withTop_eq_zero_iff]]
    exact (hτ (measurableSet_singleton _)).union (hτ (measurableSet_singleton ⊤))
  | succ m =>
    rw [show (fun ω ↦ ENat.toNat (τ ω)) ⁻¹' {m + 1} = {ω | τ ω = ((m + 1 : ℕ) : WithTop ℕ)} by
      ext ω; simp [toNat_withTop_eq_succ_iff]]
    exact hτ (measurableSet_singleton _)

end MeasurabilityOnly

section PathLawAndHitting

variable ⦃ι : Type*⦄ [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
  {p : ι → ℝ} {P : Matrix ι ι ℝ}
  (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)

private lemma markovChainLaw_hittingAfter_le_eq_eval_none (n : ℕ) :
    let μ := TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
      (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))
    μ {ω | Function.hittingAfter ω {none} 0 ≤ (n : WithTop ℕ)} = μ {ω | ω n = none} := by
  intro μ
  let ν := (phaseTypeInitPMF p hp0 hp1).toMeasure
  let κ := Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP)
  let π : (ℕ → Option ι) → (Fin (n + 1) → Option ι) := fun x i ↦ x i.val
  have hπ : Measurable π := by fun_prop
  let S₁ : Set (Fin (n + 1) → Option ι) := {w | ∃ i : Fin (n + 1), w i = none}
  let S₂ : Set (Fin (n + 1) → Option ι) := {w | w (Fin.last n) = none}
  have hpre₁ : {ω : ℕ → Option ι | Function.hittingAfter ω {none} 0 ≤ (n : WithTop ℕ)} =
      π ⁻¹' S₁ := by
    ext ω; simp only [Set.mem_ofPred_eq, hittingAfter_absorbing_le_natCast_iff, Set.mem_preimage,
      S₁, π]
    exact ⟨fun ⟨j, hjn, hj⟩ ↦ ⟨⟨j, Nat.lt_succ_of_le hjn⟩, hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hi⟩⟩
  have hsub : π ⁻¹' S₂ ⊆ π ⁻¹' S₁ := fun _ hω ↦ ⟨Fin.last n, hω⟩
  have hdiff_zero : μ ((π ⁻¹' S₁) \ (π ⁻¹' S₂)) = 0 := by
    rw [← Set.preimage_sdiff, ← Measure.map_apply hπ (MeasurableSet.of_discrete),
      show S₁ \ S₂ = ⋃ w ∈ (S₁ \ S₂), {w} by ext w; simp,
      (MeasureTheory.measure_biUnion_null_iff (Set.toFinite (S₁ \ S₂)).countable).mpr]
    intro w hw; rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ n w]
    obtain ⟨r, hr0, hr1⟩ := exists_escape_step_of_hit_not_last hw.1 hw.2
    have hzero_step : κ (w r.castSucc) {w r.succ} = 0 := by
      cases hsucc : w r.succ with
      | none => exact absurd hsucc hr1
      | some j =>
        rw [hr0, Matrix.rowStochastic.toKernel_apply_singleton,
          absorbingTransitionMatrix_val_none_some, ENNReal.coe_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero_step, mul_zero]
  rw [hpre₁, show {ω : ℕ → Option ι | ω n = none} = π ⁻¹' S₂ by ext ω; simp [S₂, π]]
  refine le_antisymm ?_ (measure_mono hsub)
  calc μ (π ⁻¹' S₁) = μ ((π ⁻¹' S₂) ∪ ((π ⁻¹' S₁) \ (π ⁻¹' S₂))) := by
        rw [Set.union_sdiff_cancel hsub]
    _ ≤ μ (π ⁻¹' S₂) + μ ((π ⁻¹' S₁) \ (π ⁻¹' S₂)) := measure_union_le _ _
    _ = μ (π ⁻¹' S₂) := by rw [hdiff_zero, add_zero]

/-- Exact finite-horizon cumulative distribution `ℙ.real {τ ≤ n} = 1 - (p ᵥ* P ^ n) ⬝ᵥ 1`. -/
theorem markovChainLaw_hittingAfter_le_real (n : ℕ) :
    (TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
      (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))).real
        {ω | Function.hittingAfter ω {none} 0 ≤ (n : WithTop ℕ)} =
      1 - (p ᵥ* P ^ n) ⬝ᵥ 1 := by
  set ν := (phaseTypeInitPMF p hp0 hp1).toMeasure
  set M := absorbingTransitionMatrix P hP
  rw [measureReal_def, markovChainLaw_hittingAfter_le_eq_eval_none hp0 hp1 hP n,
    Measure.markovChainLaw_setOf_apply_eq_comp, ← Matrix.rowStochastic.toKernel_pow]
  have hnn := Kernel.comp_apply_singleton_eq_vecMul (Matrix.rowStochastic.toKernel (M ^ n)) ν none
  rw [Matrix.rowStochastic.toMatrix_toKernel] at hnn
  have hreal : (((Matrix.rowStochastic.toKernel (M ^ n) ∘ₘ ν) {none}).toReal) =
      (((fun a : Option ι ↦ (ν {a}).toNNReal) ᵥ* (M ^ n).val) none : ℝ) :=
    congrArg NNReal.toReal hnn
  rw [hreal]; conv_lhs => simp only [Matrix.vecMul, dotProduct, Fintype.sum_option]
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum, ENNReal.coe_toNNReal_eq_toReal,
    PMF.toMeasure_apply_singleton _ none (measurableSet_singleton none),
    phaseTypeInitPMF_apply_none, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    absorbingTransitionMatrix_pow_none_none, NNReal.coe_one, mul_one]
  have hsum : ∑ i : ι, (((ν {some i}).toNNReal * (M ^ n).val (some i) none : ℝ≥0) : ℝ) =
      ∑ i : ι, p i - (p ᵥ* P ^ n) ⬝ᵥ 1 := by
    calc ∑ i : ι, (((ν {some i}).toNNReal * (M ^ n).val (some i) none : ℝ≥0) : ℝ)
        = ∑ i : ι, p i * (1 - ∑ j, (P ^ n) i j) :=
          sum_congr rfl fun i _ ↦ by
            rw [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
              PMF.toMeasure_apply_singleton _ (some i) (measurableSet_singleton (some i)),
              phaseTypeInitPMF_apply_some, ENNReal.toReal_ofReal (hp0 i),
              coe_absorbingTransitionMatrix_pow_some_none]
      _ = ∑ i : ι, p i - (p ᵥ* P ^ n) ⬝ᵥ 1 := by
          simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sum]; congr 1
          simp only [dotProduct, Matrix.vecMul, Pi.one_apply, mul_one]; exact sum_comm
  rw [hsum]; ring

/-- Exact singleton mass `ℙ {τ = n} = ENNReal.ofReal (discretePhaseTypeProb p P n)`. -/
theorem markovChainLaw_hittingAfter_eq_natCast (n : ℕ) :
    TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
      (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))
        {ω | Function.hittingAfter ω {none} 0 = (n : WithTop ℕ)} =
      ENNReal.ofReal (discretePhaseTypeProb p P n) := by
  let μ := TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
    (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))
  suffices μ.real {ω | Function.hittingAfter ω {none} 0 = (n : WithTop ℕ)} =
      discretePhaseTypeProb p P n by
    rw [← this, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  cases n with
  | zero =>
    rw [hittingAfter_absorbing_eq_zero]
    simpa [dotProduct] using markovChainLaw_hittingAfter_le_real hp0 hp1 hP 0
  | succ m =>
    have hle_m : (m : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) := by
      rw [withTop_natCast_eq_some, withTop_natCast_eq_some, WithTop.coe_le_coe]; omega
    have hsub : {ω : ℕ → Option ι | Function.hittingAfter ω {none} 0 ≤ (m : WithTop ℕ)} ⊆
        {ω | Function.hittingAfter ω {none} 0 ≤ ((m + 1 : ℕ) : WithTop ℕ)} :=
      fun _ (hω : _ ≤ (m : WithTop ℕ)) ↦ hω.trans hle_m
    rw [hittingAfter_absorbing_eq_succ,
      measureReal_sdiff hsub (measurableSet_hittingAfter_le_absorbing m),
      markovChainLaw_hittingAfter_le_real hp0 hp1 hP (m + 1),
      markovChainLaw_hittingAfter_le_real hp0 hp1 hP m,
      discretePhaseTypeProb_succ, dotProduct_one_sub_mulVec_one, Matrix.vecMul_vecMul, ← pow_succ]
    ring

/-- When `P.perronRoot < 1`, the absorption hitting time is almost surely finite. -/
theorem ae_hittingAfter_ne_top_markovChainLaw (hρ : P.perronRoot < 1) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
      (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP)),
      Function.hittingAfter ω {none} 0 ≠ ⊤ := by
  let μ := TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
    (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))
  let τ : (ℕ → Option ι) → WithTop ℕ := fun x ↦ Function.hittingAfter x {none} 0
  have hτ_meas : Measurable τ :=
    TauCeti.Probability.measurable_hittingAfter_coord (measurableSet_singleton (none : Option ι)) 0
  rw [ae_iff]; simp only [Classical.not_not]
  have hcompl : {ω | τ ω = ⊤}ᶜ = ⋃ n : ℕ, {ω | τ ω = (n : WithTop ℕ)} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    cases hτ : τ ω with
    | top => simp
    | coe n => exact ⟨fun _ ↦ ⟨n, (withTop_natCast_eq_some n).symm⟩, fun _ ↦ WithTop.coe_ne_top⟩
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ {ω | τ ω = (n : WithTop ℕ)}) := fun m n hmn ↦
    Set.disjoint_left.mpr fun _ (hm : τ _ = (m : WithTop ℕ)) (hn : τ _ = (n : WithTop ℕ)) ↦
      hmn <| by
        have heq := hm.symm.trans hn
        rw [withTop_natCast_eq_some, withTop_natCast_eq_some, WithTop.coe_inj] at heq; exact heq
  have hunion : μ {ω | τ ω = ⊤}ᶜ = 1 := by
    rw [hcompl, measure_iUnion hdisj fun n ↦ hτ_meas (measurableSet_singleton (n : WithTop ℕ))]
    dsimp only [μ, τ]; simp_rw [markovChainLaw_hittingAfter_eq_natCast hp0 hp1 hP]
    exact (ennreal_hasSum_ofReal (discretePhaseTypeProb_nonneg hp0 hp1 hP)
      (hasSum_discretePhaseTypeProb p hρ)).tsum_eq.trans ENNReal.ofReal_one
  have hadd : μ {ω | τ ω = ⊤} + μ {ω | τ ω = ⊤}ᶜ = μ Set.univ :=
    measure_add_measure_compl (hτ_meas (measurableSet_singleton ⊤))
  rw [hunion, measure_univ] at hadd
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)

/-- Under `markovChainLaw`, the `ENat.toNat` pushforward of `Function.hittingAfter` equals
`discretePhaseTypeMeasure p P hp0 hp1 hP hρ`. -/
theorem map_toNat_hittingAfter_markovChainLaw (hρ : P.perronRoot < 1) :
    (TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
      (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))).map
        (fun ω ↦ ENat.toNat (Function.hittingAfter ω {none} 0)) =
      discretePhaseTypeMeasure p P hp0 hp1 hP hρ := by
  let μ := TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
    (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))
  let τ : (ℕ → Option ι) → WithTop ℕ := fun x ↦ Function.hittingAfter x {none} 0
  have hτ_meas : Measurable τ :=
    TauCeti.Probability.measurable_hittingAfter_coord (measurableSet_singleton (none : Option ι)) 0
  have htop0 : μ {ω | τ ω = ⊤} = 0 := by
    simpa [ae_iff] using ae_hittingAfter_ne_top_markovChainLaw hp0 hp1 hP hρ
  apply Measure.ext_of_singleton; intro n
  rw [Measure.map_apply measurable_toNat_hittingAfter_absorbing (measurableSet_singleton n),
    discretePhaseTypeMeasure_singleton]
  cases n with
  | zero =>
    have hdisj : Disjoint {ω | τ ω = ((0 : ℕ) : WithTop ℕ)} {ω | τ ω = ⊤} :=
      Set.disjoint_left.mpr fun _ (h0 : _ = ((0 : ℕ) : WithTop ℕ)) htop ↦
        WithTop.coe_ne_top (h0.symm.trans htop)
    have hpre0 : (fun ω ↦ ENat.toNat (τ ω)) ⁻¹' {0} =
        {ω | τ ω = ((0 : ℕ) : WithTop ℕ)} ∪ {ω | τ ω = ⊤} := by
      ext ω; simp [toNat_withTop_eq_zero_iff]
    rw [hpre0, measure_union hdisj (hτ_meas (measurableSet_singleton ⊤)), htop0, add_zero]
    exact markovChainLaw_hittingAfter_eq_natCast hp0 hp1 hP 0
  | succ m =>
    rw [show (fun ω ↦ ENat.toNat (τ ω)) ⁻¹' {m + 1} =
          {ω | τ ω = ((m + 1 : ℕ) : WithTop ℕ)} by ext ω; simp [toNat_withTop_eq_succ_iff]]
    exact markovChainLaw_hittingAfter_eq_natCast hp0 hp1 hP (m + 1)

/-- `HasLaw` form of the absorbing Markov chain realization. -/
theorem hasLaw_toNat_hittingAfter_markovChainLaw (hρ : P.perronRoot < 1) :
    HasLaw (fun ω ↦ ENat.toNat (Function.hittingAfter ω {none} 0))
      (discretePhaseTypeMeasure p P hp0 hp1 hP hρ)
      (TauCeti.Probability.markovChainLaw (phaseTypeInitPMF p hp0 hp1).toMeasure
        (Matrix.rowStochastic.toKernel (absorbingTransitionMatrix P hP))) :=
  ⟨measurable_toNat_hittingAfter_absorbing.aemeasurable,
    map_toNat_hittingAfter_markovChainLaw hp0 hp1 hP hρ⟩

end PathLawAndHitting

end AbsorbingMarkovChain

end ProbabilityTheory
