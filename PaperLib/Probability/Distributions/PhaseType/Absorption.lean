module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.Distributions.PhaseType.LaplaceStieltjes

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Continuous-Time Phase-Type Absorption Distributions

This module develops finite-state continuous-time phase-type absorption distributions in the
representation $(\alpha, T)$ on a finite transient state space $\iota$:

1. **Initial distributions and subgenerators**: `PaperLib.ProbabilityTheory.IsPhaseTypeInit`
   (probability vectors $\alpha : \iota \to \mathbb{R}$),
   `PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator` (invertible Metzler matrices
   $T : \mathrm{Matrix}\ \iota\ \iota\ \mathbb{R}$ with nonpositive row sums, strictly negative
   diagonal entries, and exit rate vector `PaperLib.ProbabilityTheory.phaseTypeExitRate`
   $t_0 = -T \mathbf{1} \ge 0$).
2. **Augmented conservative Markov generator**: `PaperLib.ProbabilityTheory.augmentedGenerator` on
   `Option ι` with absorbing state `none`, proved to be a `Matrix.IsMarkovGenerator` whose matrix
   exponential $\exp(t Q)$ has upper-left block $\exp(t T)$, entrywise nonnegativity
   $0 \le \exp(t T)_{ij}$, and sub-stochastic row sums $\sum_j \exp(t T)_{ij} \le 1$ for $t \ge 0$.
3. **Survival function, CDF, PDF, and asymptotic absorption**:
   `PaperLib.ProbabilityTheory.phaseTypeSurvival` ($\bar{F}(t) = \alpha \exp(t T) \mathbf{1}$),
   `PaperLib.ProbabilityTheory.phaseTypeCDF` ($F(t) = 1 - \bar{F}(t)$), and
   `PaperLib.ProbabilityTheory.phaseTypePDF` ($f(t) = \alpha \exp(t T) t_0$), with
   $\bar{F}' = -f$, $F' = f$, monotonicity on $[0, \infty)$, and
   $\lim_{t \to \infty} \bar{F}(t) = 0$.
4. **Probability measure, resolvent, and Laplace–Stieltjes transforms**:
   `PaperLib.ProbabilityTheory.phaseTypeMeasure` on $\mathbb{R}$, invertibility of $s I - T$ for
   $s \ge 0$, `PaperLib.ProbabilityTheory.phaseTypeResolvent` $R(s) = (s I - T)^{-1}$, and the
   closed-form formulas $L_\mu(s) = \alpha (s I - T)^{-1} t_0$ ($s \ge 0$) and
   $L_{\mu, n}(s) = n!\,\alpha (s I - T)^{-(n+1)} t_0$ ($s > 0$).
5. **Canonical witnesses and sharpness**: exponential ($\mathrm{Fin}\ 1$), $k$-phase Erlang
   ($\mathrm{Fin}\ k$), and $k$-phase hyperexponential ($\mathrm{Fin}\ k$) representations,
   together with a non-invertible Metzler counterexample showing invertibility cannot be omitted.

## Main definitions

* `PaperLib.ProbabilityTheory.IsPhaseTypeInit`,
  `PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator`,
  `PaperLib.ProbabilityTheory.phaseTypeExitRate`: phase-type initial distributions, transient
  subgenerator matrices, and exit rate vectors.
* `PaperLib.ProbabilityTheory.augmentedGenerator`: conservative CTMC generator on `Option ι`.
* `PaperLib.ProbabilityTheory.phaseTypeSurvival`, `PaperLib.ProbabilityTheory.phaseTypeCDF`,
  `PaperLib.ProbabilityTheory.phaseTypePDF`, `PaperLib.ProbabilityTheory.phaseTypeMeasure`,
  `PaperLib.ProbabilityTheory.phaseTypeResolvent`: survival function, CDF, density, Borel law,
  and matrix resolvent.
* `PaperLib.ProbabilityTheory.expPhaseTypeInit`,
  `PaperLib.ProbabilityTheory.expPhaseTypeSubgenerator`,
  `PaperLib.ProbabilityTheory.erlangPhaseTypeInit`,
  `PaperLib.ProbabilityTheory.erlangPhaseTypeSubgenerator`,
  `PaperLib.ProbabilityTheory.hyperexpPhaseTypeSubgenerator`: canonical exponential, Erlang, and
  hyperexponential representations.

## Main results

* `PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator.diag_neg`,
  `PaperLib.ProbabilityTheory.isMarkovGenerator_augmentedGenerator`,
  `PaperLib.ProbabilityTheory.exp_smul_augmentedGenerator_some_some`,
  `PaperLib.ProbabilityTheory.exp_smul_augmentedGenerator_some_none`,
  `PaperLib.ProbabilityTheory.exp_smul_augmentedGenerator_none_some`,
  `PaperLib.ProbabilityTheory.exp_smul_augmentedGenerator_none_none`,
  `PaperLib.ProbabilityTheory.exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator`,
  `PaperLib.ProbabilityTheory.sum_exp_smul_row_le_one_of_isPhaseTypeSubgenerator`.
* `PaperLib.ProbabilityTheory.hasDerivAt_phaseTypeSurvival`,
  `PaperLib.ProbabilityTheory.hasDerivAt_phaseTypeCDF`,
  `PaperLib.ProbabilityTheory.antitoneOn_phaseTypeSurvival`,
  `PaperLib.ProbabilityTheory.tendsto_phaseTypeSurvival_atTop`.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_phaseTypeMeasure`,
  `PaperLib.ProbabilityTheory.phaseTypeMeasure_Iio_zero`,
  `PaperLib.ProbabilityTheory.phaseTypeMeasure_Ioc_zero`.
* `PaperLib.ProbabilityTheory.isUnit_smul_one_sub`,
  `PaperLib.ProbabilityTheory.laplaceStieltjes_phaseTypeMeasure`,
  `PaperLib.ProbabilityTheory.laplaceStieltjesDeriv_phaseTypeMeasure`.
* `PaperLib.ProbabilityTheory.not_isPhaseTypeSubgenerator_zero_fin_one`.

## References

* G. Latouche and V. Ramaswami, *Introduction to Matrix Analytic Methods in Stochastic Modeling*,
  SIAM, 1999, DOI `10.1137/1.9780898719734`.
* M. Bladt and B. F. Nielsen, *Matrix-Exponential Distributions in Applied Probability*,
  Springer, 2017, DOI `10.1007/978-1-4939-7049-0`.
* C. A. O'Cinneide, *Characterization of phase-type distributions*, Comm. Statist. Stochastic
  Models **6** (1990), no. 1, 1–57, DOI `10.1080/15326349908807134`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* Muhammad El-Taha, Thomas Michaud, *An Efficient Method to Compute the Stationary Probabilities
  of the $GI^X/M/c/N$ Model*, arXiv:2212.09527 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Phase-type initial distributions and subgenerator matrices -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- An initial probability vector `α : ι → ℝ` on transient phases: entrywise nonnegative with
total mass `1`. -/
def IsPhaseTypeInit (α : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsPhaseTypeInit`. -/
theorem isPhaseTypeInit_def (α : ι → ℝ) :
    IsPhaseTypeInit α ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 := Iff.rfl

/-- `IsPhaseTypeInit α` holds if and only if `α` is entrywise nonnegative and sums to `1`. -/
@[grind =]
theorem isPhaseTypeInit_iff {α : ι → ℝ} :
    IsPhaseTypeInit α ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 := Iff.rfl

/-- Every coordinate of a phase-type initial vector is nonnegative. -/
theorem IsPhaseTypeInit.nonneg {α : ι → ℝ} (hα : IsPhaseTypeInit α) (i : ι) : 0 ≤ α i := hα.1 i

/-- The coordinates of a phase-type initial vector sum to `1`. -/
theorem IsPhaseTypeInit.sum_eq_one {α : ι → ℝ} (hα : IsPhaseTypeInit α) : ∑ i, α i = 1 := hα.2

/-- Every coordinate of a phase-type initial vector is at most `1`. -/
theorem IsPhaseTypeInit.le_one {α : ι → ℝ} (hα : IsPhaseTypeInit α) (i : ι) : α i ≤ 1 := by
  calc α i ≤ ∑ j, α j := Finset.single_le_sum (fun j _ ↦ hα.nonneg j) (Finset.mem_univ i)
    _ = 1 := hα.sum_eq_one

/-- Any index type supporting a phase-type initial vector is nonempty. -/
theorem IsPhaseTypeInit.nonempty {α : ι → ℝ} (hα : IsPhaseTypeInit α) : Nonempty ι := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have hsum := hα.sum_eq_one; simp at hsum

/-- Absorption (exit) rate vector `t₀ i = -∑ j, T i j` from transient phase `i` to the absorbing
state. -/
def phaseTypeExitRate (T : Matrix ι ι ℝ) (i : ι) : ℝ := -∑ j, T i j

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypeExitRate`. -/
theorem phaseTypeExitRate_def (T : Matrix ι ι ℝ) (i : ι) :
    phaseTypeExitRate T i = -∑ j, T i j := by rfl

/-- Entrywise identity `(∑ j, T i j) + phaseTypeExitRate T i = 0`. -/
theorem sum_row_add_phaseTypeExitRate (T : Matrix ι ι ℝ) (i : ι) :
    (∑ j, T i j) + phaseTypeExitRate T i = 0 := by simp [phaseTypeExitRate_def]

/-- Vector identity `T *ᵥ 1 + phaseTypeExitRate T = 0`. -/
theorem mulVec_one_add_phaseTypeExitRate (T : Matrix ι ι ℝ) :
    T *ᵥ (fun _ ↦ (1 : ℝ)) + phaseTypeExitRate T = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, phaseTypeExitRate_def]

/-- Vector identity `phaseTypeExitRate T = -T *ᵥ 1`. -/
theorem phaseTypeExitRate_eq_neg_mulVec_one (T : Matrix ι ι ℝ) :
    phaseTypeExitRate T = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
  ext i; simp [Matrix.mulVec, dotProduct, phaseTypeExitRate_def]

section Subgenerator

variable [DecidableEq ι]

/-- A continuous-time phase-type subgenerator `T : Matrix ι ι ℝ`: an invertible Metzler matrix
whose rows have nonpositive sums. -/
def IsPhaseTypeSubgenerator (T : Matrix ι ι ℝ) : Prop :=
  T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ IsUnit T

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator`. -/
theorem isPhaseTypeSubgenerator_def (T : Matrix ι ι ℝ) :
    IsPhaseTypeSubgenerator T ↔ T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ IsUnit T := Iff.rfl

/-- `IsPhaseTypeSubgenerator T` holds if and only if `T` is Metzler, has nonpositive row sums,
and is a unit. -/
@[grind =]
theorem isPhaseTypeSubgenerator_iff {T : Matrix ι ι ℝ} :
    IsPhaseTypeSubgenerator T ↔ T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ IsUnit T := Iff.rfl

/-- Every phase-type subgenerator is a Metzler matrix. -/
theorem IsPhaseTypeSubgenerator.isMetzler {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) :
    T.IsMetzler := hT.1

/-- Off-diagonal entries of a phase-type subgenerator are nonnegative. -/
theorem IsPhaseTypeSubgenerator.offDiag {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {i j : ι} (hij : i ≠ j) : 0 ≤ T i j := hT.1.offDiag hij

/-- Every row of a phase-type subgenerator has nonpositive sum. -/
theorem IsPhaseTypeSubgenerator.row_sum_nonpos {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    (i : ι) : ∑ j, T i j ≤ 0 := hT.2.1 i

/-- Every phase-type subgenerator is invertible (`IsUnit`). -/
theorem IsPhaseTypeSubgenerator.isUnit {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) :
    IsUnit T := hT.2.2

/-- Exit rates of a phase-type subgenerator are nonnegative. -/
theorem phaseTypeExitRate_nonneg {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) (i : ι) :
    0 ≤ phaseTypeExitRate T i := neg_nonneg.mpr (hT.row_sum_nonpos i)

/-- Diagonal entries of a phase-type subgenerator are nonpositive. -/
theorem IsPhaseTypeSubgenerator.diag_nonpos {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    (i : ι) : T i i ≤ 0 := by
  have hsum : T i i + ∑ j ∈ Finset.univ.erase i, T i j ≤ 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hT.row_sum_nonpos i
  linarith [Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun j ↦ T i j) fun _ hj ↦
    hT.offDiag (Finset.ne_of_mem_erase hj).symm]

/-- Diagonal entries of a phase-type subgenerator are strictly negative, because invertibility
precludes an identically zero row. -/
theorem IsPhaseTypeSubgenerator.diag_neg {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    (i : ι) : T i i < 0 := by
  refine lt_of_le_of_ne (hT.diag_nonpos i) fun hdiag0 ↦ ?_
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, T i j ≤ 0 := by
    have hsum := hT.row_sum_nonpos i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag0, zero_add] at hsum; exact hsum
  have hoff_zero : ∀ j ∈ Finset.univ.erase i, T i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ hj ↦
      hT.offDiag (Finset.ne_of_mem_erase hj).symm).mp
      (le_antisymm hoff_sum (Finset.sum_nonneg fun _ hj ↦
        hT.offDiag (Finset.ne_of_mem_erase hj).symm))
  have hrow0 : ∀ j, T i j = 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact hdiag0
    · exact hoff_zero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  obtain ⟨u, rfl⟩ := hT.isUnit
  have hvec : (Pi.single i (1 : ℝ) ᵥ* (u : Matrix ι ι ℝ)) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hrow0 j
  have hid : (Pi.single i (1 : ℝ) ᵥ* (u : Matrix ι ι ℝ)) ᵥ* (↑u⁻¹ : Matrix ι ι ℝ) =
      Pi.single i (1 : ℝ) := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  rw [hvec, Matrix.zero_vecMul] at hid
  simpa using congr_fun hid i

end Subgenerator

end Definitions

/-! ### 2. Augmented conservative CTMC generator and matrix exponential block structure -/

section AugmentedGenerator

variable {ι : Type*} [Fintype ι]

/-- Conservative continuous-time Markov generator on `Option ι` obtained by adjoining the
absorbing state `none` to a transient rate matrix `T : Matrix ι ι ℝ`. -/
def augmentedGenerator (T : Matrix ι ι ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | some i, some j => T i j
    | some i, none => phaseTypeExitRate T i
    | none, _ => 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.augmentedGenerator`. -/
theorem augmentedGenerator_def (T : Matrix ι ι ℝ) :
    augmentedGenerator T = Matrix.of fun a b ↦ match a, b with
      | some i, some j => T i j
      | some i, none => phaseTypeExitRate T i
      | none, _ => 0 := by rfl

/-- Transient-to-transient block entry of `augmentedGenerator T`. -/
@[simp, grind =]
theorem augmentedGenerator_some_some (T : Matrix ι ι ℝ) (i j : ι) :
    augmentedGenerator T (some i) (some j) = T i j := by rfl

/-- Transient-to-absorbing column entry of `augmentedGenerator T`. -/
@[simp, grind =]
theorem augmentedGenerator_some_none (T : Matrix ι ι ℝ) (i : ι) :
    augmentedGenerator T (some i) none = phaseTypeExitRate T i := by rfl

/-- Absorbing row entries of `augmentedGenerator T` vanish identically. -/
@[simp, grind =]
theorem augmentedGenerator_none (T : Matrix ι ι ℝ) (b : Option ι) :
    augmentedGenerator T none b = 0 := by rfl

/-- Whenever `T` is a phase-type subgenerator, `augmentedGenerator T` is a conservative Markov
generator on `Option ι`. -/
theorem isMarkovGenerator_augmentedGenerator [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) :
    (augmentedGenerator T).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · cases a with
    | none => simp
    | some i =>
      cases b with
      | none => exact phaseTypeExitRate_nonneg hT i
      | some j => exact hT.offDiag fun hij ↦ hab (congrArg some hij)
  · cases a with
    | none => simp
    | some i =>
      rw [Fintype.sum_option]; simp [sum_row_add_phaseTypeExitRate, add_comm]

section SemigroupBlock

variable [DecidableEq ι]

private lemma augmentedGenerator_pow_none_some (T : Matrix ι ι ℝ) (n : ℕ) (j : ι) :
    (augmentedGenerator T ^ n) none (some j) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Matrix.mul_apply, Fintype.sum_option]; simp [ih]

private lemma augmentedGenerator_pow_some_some (T : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    (augmentedGenerator T ^ n) (some i) (some j) = (T ^ n) i j := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_option]
    simp [ih, augmentedGenerator_pow_none_some]

private lemma augmentedGenerator_pow_none_none_succ (T : Matrix ι ι ℝ) (n : ℕ) :
    (augmentedGenerator T ^ (n + 1)) none none = 0 := by
  rw [pow_succ', Matrix.mul_apply, Fintype.sum_option]; simp

private lemma hasSum_exp_smul_apply {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (t : ℝ) (a b : S) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) * (A ^ n) a b)
      (NormedSpace.exp (t • A) a b) := by
  have hser : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ((t • A) ^ n))
      (NormedSpace.exp (t • A)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  let eval : Matrix S S ℝ →+ ℝ := ⟨⟨fun M ↦ M a b, rfl⟩, fun _ _ ↦ rfl⟩
  refine (hser.map eval (continuous_apply_apply a b)).congr_fun fun n ↦ ?_
  change ((n.factorial : ℝ)⁻¹ * t ^ n) * (A ^ n) a b = (((n.factorial : ℝ)⁻¹) • ((t • A) ^ n)) a b
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Upper-left transient block of `NormedSpace.exp (t • augmentedGenerator T)` equals
`NormedSpace.exp (t • T)`. -/
theorem exp_smul_augmentedGenerator_some_some (T : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    NormedSpace.exp (t • augmentedGenerator T) (some i) (some j) = NormedSpace.exp (t • T) i j := by
  have h1 := (hasSum_exp_smul_apply (augmentedGenerator T) t (some i) (some j)).congr_fun
    fun n ↦ by rw [augmentedGenerator_pow_some_some]
  exact h1.unique (hasSum_exp_smul_apply T t i j)

/-- Absorbing-to-transient entries of `NormedSpace.exp (t • augmentedGenerator T)` vanish. -/
theorem exp_smul_augmentedGenerator_none_some (T : Matrix ι ι ℝ) (t : ℝ) (j : ι) :
    NormedSpace.exp (t • augmentedGenerator T) none (some j) = 0 := by
  have h1 := hasSum_exp_smul_apply (augmentedGenerator T) t none (some j)
  have h0 : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) *
      (augmentedGenerator T ^ n) none (some j)) = 0 :=
    funext fun n ↦ by rw [augmentedGenerator_pow_none_some, mul_zero]; rfl
  rw [h0] at h1
  exact h1.unique hasSum_zero

/-- Absorbing-to-absorbing diagonal entry of `NormedSpace.exp (t • augmentedGenerator T)` equals
`1`. -/
theorem exp_smul_augmentedGenerator_none_none (T : Matrix ι ι ℝ) (t : ℝ) :
    NormedSpace.exp (t • augmentedGenerator T) none none = 1 := by
  have hsingle : HasSum (fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * t ^ n) * (augmentedGenerator T ^ n) none none) 1 := by
    convert hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * t ^ n) * (augmentedGenerator T ^ n) none none) fun n hn ↦ ?_ using 1
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [augmentedGenerator_pow_none_none_succ]
  exact (hasSum_exp_smul_apply (augmentedGenerator T) t none none).unique hsingle

/-- Transient-to-absorbing column entry of `NormedSpace.exp (t • augmentedGenerator T)` equals
the total absorption probability `1 - ∑ j, NormedSpace.exp (t • T) i j`. -/
theorem exp_smul_augmentedGenerator_some_none {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    (t : ℝ) (i : ι) :
    NormedSpace.exp (t • augmentedGenerator T) (some i) none =
      1 - ∑ j, NormedSpace.exp (t • T) i j := by
  have hrow := Matrix.sum_exp_smul_row_eq_one
    (isMarkovGenerator_augmentedGenerator hT).row_sum t (some i)
  rw [Fintype.sum_option] at hrow
  simp_rw [exp_smul_augmentedGenerator_some_some] at hrow
  linarith

/-- For a phase-type subgenerator `T` and `t ≥ 0`, every entry of `NormedSpace.exp (t • T)` is
nonnegative. -/
theorem exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    0 ≤ NormedSpace.exp (t • T) i j := by
  rw [← exp_smul_augmentedGenerator_some_some T t i j]
  exact (Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_augmentedGenerator hT) ht).nonneg (some i) (some j)

/-- For a phase-type subgenerator `T` and `t ≥ 0`, `NormedSpace.exp (t • T)` is entrywise
nonnegative. -/
theorem isEntrywiseNonneg_exp_smul_of_isPhaseTypeSubgenerator {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • T)).IsEntrywiseNonneg :=
  fun i j ↦ exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT ht i j

/-- For a phase-type subgenerator `T` and `t ≥ 0`, every row of `NormedSpace.exp (t • T)` sums to
at most `1`. -/
theorem sum_exp_smul_row_le_one_of_isPhaseTypeSubgenerator {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ∑ j, NormedSpace.exp (t • T) i j ≤ 1 := by
  have hnonneg := (Matrix.isStochasticMatrix_exp_smul
    (isMarkovGenerator_augmentedGenerator hT) ht).nonneg (some i) none
  rw [exp_smul_augmentedGenerator_some_none hT t i] at hnonneg
  linarith

end SemigroupBlock

end AugmentedGenerator

/-! ### 3. Survival function, CDF, PDF, differentiability, and asymptotic absorption -/

section SurvivalCdfPdf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Survival function $\bar{F}(t) = \sum_{i, j} \alpha_i (\exp(t T))_{ij}$ of a phase-type
representation $(\alpha, T)$. -/
noncomputable def phaseTypeSurvival (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, α i * NormedSpace.exp (t • T) i j

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypeSurvival`. -/
theorem phaseTypeSurvival_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    phaseTypeSurvival α T t = ∑ i, ∑ j, α i * NormedSpace.exp (t • T) i j := by rfl

/-- Cumulative distribution function $F(t) = 1 - \bar{F}(t)$ of a phase-type representation
$(\alpha, T)$. -/
noncomputable def phaseTypeCDF (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  1 - phaseTypeSurvival α T t

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypeCDF`. -/
theorem phaseTypeCDF_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    phaseTypeCDF α T t = 1 - phaseTypeSurvival α T t := by rfl

/-- Probability density function $f(t) = \sum_{i, j} \alpha_i (\exp(t T))_{ij} t_0(j)$ of a
phase-type representation $(\alpha, T)$ on $[0, \infty)$. -/
noncomputable def phaseTypePDF (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, α i * NormedSpace.exp (t • T) i j * phaseTypeExitRate T j

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypePDF`. -/
theorem phaseTypePDF_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    phaseTypePDF α T t =
      ∑ i, ∑ j, α i * NormedSpace.exp (t • T) i j * phaseTypeExitRate T j := by rfl

/-- Vector-matrix inner-product form of `phaseTypeSurvival`. -/
theorem phaseTypeSurvival_eq_dotProduct (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    phaseTypeSurvival α T t = α ⬝ᵥ (NormedSpace.exp (t • T) *ᵥ (fun _ ↦ (1 : ℝ))) := by
  simp [phaseTypeSurvival_def, dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Vector-matrix inner-product form of `phaseTypePDF`. -/
theorem phaseTypePDF_eq_dotProduct (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    phaseTypePDF α T t = α ⬝ᵥ (NormedSpace.exp (t • T) *ᵥ phaseTypeExitRate T) := by
  simp [phaseTypePDF_def, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- At `t = 0`, the phase-type survival function equals `1`. -/
theorem phaseTypeSurvival_zero {α : ι → ℝ} (hα : IsPhaseTypeInit α) (T : Matrix ι ι ℝ) :
    phaseTypeSurvival α T 0 = 1 := by
  simp [phaseTypeSurvival_def, NormedSpace.exp_zero, Matrix.one_apply, hα.sum_eq_one]

/-- At `t = 0`, the phase-type CDF equals `0` (no atom at zero). -/
theorem phaseTypeCDF_zero {α : ι → ℝ} (hα : IsPhaseTypeInit α) (T : Matrix ι ι ℝ) :
    phaseTypeCDF α T 0 = 0 := by rw [phaseTypeCDF_def, phaseTypeSurvival_zero hα T, sub_self]

/-- For `t ≥ 0`, the phase-type survival function is nonnegative. -/
theorem phaseTypeSurvival_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phaseTypeSurvival α T t :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hα.nonneg i) (exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT ht i j)

/-- For `t ≥ 0`, the phase-type survival function is at most `1`. -/
theorem phaseTypeSurvival_le_one {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) : phaseTypeSurvival α T t ≤ 1 := by
  calc phaseTypeSurvival α T t
      = ∑ i, α i * ∑ j, NormedSpace.exp (t • T) i j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, α i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (sum_exp_smul_row_le_one_of_isPhaseTypeSubgenerator hT ht i) (hα.nonneg i)
    _ = 1 := by simp [hα.sum_eq_one]

/-- For `t ≥ 0`, the phase-type CDF is nonnegative. -/
theorem phaseTypeCDF_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phaseTypeCDF α T t :=
  sub_nonneg.mpr (phaseTypeSurvival_le_one hα hT ht)

/-- For `t ≥ 0`, the phase-type CDF is at most `1`. -/
theorem phaseTypeCDF_le_one {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) : phaseTypeCDF α T t ≤ 1 :=
  sub_le_self 1 (phaseTypeSurvival_nonneg hα hT ht)

/-- For `t ≥ 0`, the phase-type density `phaseTypePDF α T t` is nonnegative. -/
theorem phaseTypePDF_nonneg {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phaseTypePDF α T t :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hα.nonneg i)
      (exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT ht i j))
      (phaseTypeExitRate_nonneg hT j)

/-- Global continuity of `phaseTypeSurvival α T`. -/
theorem continuous_phaseTypeSurvival (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    Continuous (phaseTypeSurvival α T) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul T))

/-- Global continuity of `phaseTypeCDF α T`. -/
theorem continuous_phaseTypeCDF (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    Continuous (phaseTypeCDF α T) := continuous_const.sub (continuous_phaseTypeSurvival α T)

/-- Global continuity of `phaseTypePDF α T`. -/
theorem continuous_phaseTypePDF (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    Continuous (phaseTypePDF α T) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul ((continuous_apply_apply i j).comp
      (Matrix.continuous_exp_smul T))).mul continuous_const

/-- Differentiation of the phase-type survival function:
$\frac{\mathrm{d}}{\mathrm{d}t} \bar{F}(t) = -f(t)$. -/
theorem hasDerivAt_phaseTypeSurvival (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (phaseTypeSurvival α T) (-phaseTypePDF α T t) t := by
  have hsum : HasDerivAt (phaseTypeSurvival α T)
      (∑ i, ∑ j, α i * (NormedSpace.exp (t • T) * T) i j) t := by
    convert HasDerivAt.sum fun i _ ↦ HasDerivAt.sum fun j _ ↦
      (Matrix.hasDerivAt_exp_smul_apply T i j t).const_mul (α i) using 1
    ext u; simp [phaseTypeSurvival_def]
  have heq : ∑ i, ∑ j, α i * (NormedSpace.exp (t • T) * T) i j = -phaseTypePDF α T t := by
    calc ∑ i, ∑ j, α i * (NormedSpace.exp (t • T) * T) i j
        = ∑ i, ∑ j, ∑ k, α i * NormedSpace.exp (t • T) i k * T k j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ i, ∑ k, ∑ j, α i * NormedSpace.exp (t • T) i k * T k j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ k, α i * NormedSpace.exp (t • T) i k * ∑ j, T k j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = -phaseTypePDF α T t := by
          simp [phaseTypePDF_def, phaseTypeExitRate_def, Finset.sum_neg_distrib]
  rwa [heq] at hsum

/-- Differentiation of the phase-type CDF:
$\frac{\mathrm{d}}{\mathrm{d}t} F(t) = f(t)$. -/
theorem hasDerivAt_phaseTypeCDF (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (phaseTypeCDF α T) (phaseTypePDF α T t) t := by
  change HasDerivAt (fun u ↦ 1 - phaseTypeSurvival α T u) (phaseTypePDF α T t) t
  rw [← neg_neg (phaseTypePDF α T t)]
  exact (hasDerivAt_phaseTypeSurvival α T t).const_sub (1 : ℝ)

/-- Fundamental theorem of calculus for the phase-type density:
$\int_0^t f(u)\,\mathrm{d}u = F(t)$ for all $t \in \mathbb{R}$. -/
theorem intervalIntegral_phaseTypePDF {α : ι → ℝ} (hα : IsPhaseTypeInit α) (T : Matrix ι ι ℝ)
    (t : ℝ) : ∫ u in (0 : ℝ)..t, phaseTypePDF α T u = phaseTypeCDF α T t := by
  have hint : IntervalIntegrable (phaseTypePDF α T) volume 0 t :=
    (continuous_phaseTypePDF α T).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_phaseTypeCDF α T u) hint, phaseTypeCDF_zero hα T, sub_zero]

/-- The phase-type survival function is antitone on `[0, ∞)`. -/
theorem antitoneOn_phaseTypeSurvival {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) : AntitoneOn (phaseTypeSurvival α T) (Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuous_phaseTypeSurvival α T).continuousOn
    (fun t _ ↦ (hasDerivAt_phaseTypeSurvival α T t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hasDerivAt_phaseTypeSurvival α T t).deriv]
      exact neg_nonpos.mpr (phaseTypePDF_nonneg hα hT (interior_subset ht))

/-- Monotone decay inequality `phaseTypeSurvival α T t₂ ≤ phaseTypeSurvival α T t₁` for
`0 ≤ t₁ ≤ t₂`. -/
theorem phaseTypeSurvival_le_of_le {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    phaseTypeSurvival α T t₂ ≤ phaseTypeSurvival α T t₁ :=
  antitoneOn_phaseTypeSurvival hα hT ht₁ (ht₁.trans hle) hle

/-- The phase-type CDF is monotone on `[0, ∞)`. -/
theorem monotoneOn_phaseTypeCDF {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) : MonotoneOn (phaseTypeCDF α T) (Ici 0) :=
  fun _ ht₁ _ ht₂ hle ↦ sub_le_sub_left (antitoneOn_phaseTypeSurvival hα hT ht₁ ht₂ hle) 1

private lemma matrixIntervalIntegral_exp_smul_eq {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) (t : ℝ) :
    Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • T)) 0 t =
      (↑hT.isUnit.unit⁻¹ : Matrix ι ι ℝ) * (NormedSpace.exp (t • T) - 1) := by
  have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral T 0 t
  rw [zero_smul, NormedSpace.exp_zero] at hftc
  have hcomm : (fun u ↦ NormedSpace.exp (u • T) * T) = fun u ↦ T * NormedSpace.exp (u • T) :=
    funext fun u ↦ Matrix.exp_smul_mul_self T u
  rw [hcomm, Matrix.matrixIntervalIntegral_const_mul T fun k j ↦
    Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul T) 0 t k j] at hftc
  calc Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • T)) 0 t
      = (↑hT.isUnit.unit⁻¹ : Matrix ι ι ℝ) *
          ((hT.isUnit.unit : Matrix ι ι ℝ) *
            Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • T)) 0 t) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (↑hT.isUnit.unit⁻¹ : Matrix ι ι ℝ) * (NormedSpace.exp (t • T) - 1) := by
        rw [IsUnit.unit_spec, ← hftc]

private lemma intervalIntegral_phaseTypeSurvival_le {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, phaseTypeSurvival α T u ≤
      ∑ i : ι, ∑ _j : ι, α i * ∑ k : ι, |(↑hT.isUnit.unit⁻¹ : Matrix ι ι ℝ) i k| * 2 := by
  have hint_exp (i j : ι) :
      IntervalIntegrable (fun u ↦ NormedSpace.exp (u • T) i j) volume 0 t :=
    Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul T) 0 t i j
  have hrew : ∫ u in (0 : ℝ)..t, phaseTypeSurvival α T u =
      ∑ i, ∑ j, α i * Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • T)) 0 t i j := by
    change ∫ u in (0 : ℝ)..t, ∑ i : ι, ∑ j : ι, α i * NormedSpace.exp (u • T) i j = _
    rw [intervalIntegral.integral_finsetSum
      (f := fun i u ↦ ∑ j : ι, α i * NormedSpace.exp (u • T) i j)
      (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
        ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul T))).intervalIntegrable 0 t)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun j u ↦ α i * NormedSpace.exp (u • T) i j)
      (fun j _ ↦ (hint_exp i j).const_mul (α i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, Matrix.matrixIntervalIntegral_apply]
  rw [hrew, matrixIntervalIntegral_exp_smul_eq hT t]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hα.nonneg i)
  rw [Matrix.mul_apply]
  refine (le_abs_self _).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h01 : 0 ≤ NormedSpace.exp (t • T) k j ∧ NormedSpace.exp (t • T) k j ≤ 1 :=
    ⟨exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT ht k j,
      (Finset.single_le_sum (fun l _ ↦ exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT ht k l)
        (Finset.mem_univ j)).trans (sum_exp_smul_row_le_one_of_isPhaseTypeSubgenerator hT ht k)⟩
  simp only [Matrix.sub_apply]
  by_cases hkj : k = j
  · subst hkj; rw [Matrix.one_apply_eq, abs_le]; constructor <;> linarith
  · rw [Matrix.one_apply_ne hkj, sub_zero, abs_of_nonneg h01.1]; linarith

/-- **Certainty of eventual absorption**: for any phase-type representation `(α, T)`, the
survival probability `phaseTypeSurvival α T t` vanishes as `t → ∞`. -/
theorem tendsto_phaseTypeSurvival_atTop {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) :
    Tendsto (phaseTypeSurvival α T) atTop (𝓝 0) := by
  let C : ℝ := ∑ i : ι, ∑ _ : ι, α i * ∑ k : ι, |(↑hT.isUnit.unit⁻¹ : Matrix ι ι ℝ) i k| * 2
  have hupper : ∀ᶠ t : ℝ in atTop, phaseTypeSurvival α T t ≤ C / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [le_div_iff₀ ht]
    have hconst : phaseTypeSurvival α T t * t = ∫ _ in (0 : ℝ)..t, phaseTypeSurvival α T t := by
      simp [mul_comm]
    rw [hconst]
    exact (intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      ((continuous_phaseTypeSurvival α T).intervalIntegrable 0 t) fun u hu ↦
        phaseTypeSurvival_le_of_le hα hT hu.1 hu.2).trans
      (intervalIntegral_phaseTypeSurvival_le hα hT ht.le)
  have hzero : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      phaseTypeSurvival_nonneg hα hT ht) hupper

/-- As `t → ∞`, the phase-type CDF `phaseTypeCDF α T t` converges to `1`. -/
theorem tendsto_phaseTypeCDF_atTop {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) :
    Tendsto (phaseTypeCDF α T) atTop (𝓝 1) := by
  have h1 : (1 : ℝ) = 1 - 0 := by ring
  rw [h1]
  exact tendsto_const_nhds.sub (tendsto_phaseTypeSurvival_atTop hα hT)

end SurvivalCdfPdf

/-! ### 4. Phase-type probability measure on `ℝ` -/

section PhaseTypeMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Borel probability measure on `ℝ` associated with a phase-type representation `(α, T)`,
defined via Lebesgue density `ENNReal.ofReal ((Set.Ici 0).indicator (phaseTypePDF α T) t)`. -/
noncomputable def phaseTypeMeasure (α : ι → ℝ) (T : Matrix ι ι ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal ((Ici (0 : ℝ)).indicator (phaseTypePDF α T) t))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypeMeasure`. -/
theorem phaseTypeMeasure_def (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    phaseTypeMeasure α T =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ici (0 : ℝ)).indicator (phaseTypePDF α T) t)) :=
  by rfl

/-- The phase-type measure assigns zero mass to `(-∞, 0)`. -/
theorem phaseTypeMeasure_Iio_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    phaseTypeMeasure α T (Iio 0) = 0 := by
  rw [phaseTypeMeasure_def, withDensity_apply _ measurableSet_Iio]
  have hzero : EqOn (fun t ↦ ENNReal.ofReal ((Ici (0 : ℝ)).indicator (phaseTypePDF α T) t))
      (fun _ ↦ 0) (Iio 0) := fun t ht ↦ by simp [not_le.mpr ht]
  rw [setLIntegral_congr_fun measurableSet_Iio hzero]; simp

private lemma phaseTypeMeasure_singleton_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    phaseTypeMeasure α T {0} = 0 := by
  rw [phaseTypeMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ (by simp)

private lemma phaseTypeMeasure_Ioc_zero_ennreal {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) :
    phaseTypeMeasure α T (Ioc 0 t) = ENNReal.ofReal (phaseTypeCDF α T t) := by
  rw [phaseTypeMeasure_def, withDensity_apply _ measurableSet_Ioc]
  have hcongr : ∀ᵐ u ∂volume.restrict (Ioc 0 t),
      ENNReal.ofReal ((Ici (0 : ℝ)).indicator (phaseTypePDF α T) u) =
        ENNReal.ofReal (phaseTypePDF α T u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu.1.le)]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((continuous_phaseTypePDF α T).integrableOn_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ phaseTypePDF_nonneg hα hT hu.1.le),
    ← intervalIntegral.integral_of_le ht, intervalIntegral_phaseTypePDF hα T t]

/-- On `(0, t]` (`t ≥ 0`), the real mass of `phaseTypeMeasure α T` equals `phaseTypeCDF α T t`. -/
theorem phaseTypeMeasure_Ioc_zero {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) :
    (phaseTypeMeasure α T).real (Ioc 0 t) = phaseTypeCDF α T t := by
  rw [measureReal_def, phaseTypeMeasure_Ioc_zero_ennreal hα hT ht,
    ENNReal.toReal_ofReal (phaseTypeCDF_nonneg hα hT ht)]

private lemma Ioi_zero_eq_iUnion_Ioc : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n + 1 : ℝ) := by
  ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hx, by linarith⟩

/-- On `(-∞, t]` (`t ≥ 0`), the real mass of `phaseTypeMeasure α T` equals `phaseTypeCDF α T t`. -/
theorem phaseTypeMeasure_Iic {α : ι → ℝ} (hα : IsPhaseTypeInit α) {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {t : ℝ} (ht : 0 ≤ t) :
    (phaseTypeMeasure α T).real (Iic t) = phaseTypeCDF α T t := by
  have hunion : Iic t = Iio 0 ∪ ({0} ∪ Ioc 0 t) := by
    ext x; simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff, mem_Ioc]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (hx | rfl | ⟨_, hx⟩); exacts [hx.le.trans ht, ht, hx]
  rw [measureReal_def, hunion,
    measure_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hx2 with rfl | hx2; exacts [lt_irrefl 0 hx1, lt_asymm hx1 hx2.1])
      ((measurableSet_singleton 0).union measurableSet_Ioc),
    measure_union (by simp) measurableSet_Ioc, phaseTypeMeasure_Iio_zero,
    phaseTypeMeasure_singleton_zero, zero_add, zero_add,
    ← measureReal_def, phaseTypeMeasure_Ioc_zero hα hT ht]

/-- Total mass of `phaseTypeMeasure α T` equals `1`. -/
theorem phaseTypeMeasure_univ {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) :
    phaseTypeMeasure α T univ = 1 := by
  have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
    exact lt_trichotomy x 0
  have hlim_meas : Tendsto (fun n : ℕ ↦ phaseTypeMeasure α T (Ioc 0 (n + 1 : ℝ)))
      atTop (𝓝 (phaseTypeMeasure α T (Ioi 0))) := by
    rw [Ioi_zero_eq_iUnion_Ioc]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦
      Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hlim_cdf : Tendsto (fun n : ℕ ↦ phaseTypeMeasure α T (Ioc 0 (n + 1 : ℝ)))
      atTop (𝓝 1) := by
    have hfun : (fun n : ℕ ↦ phaseTypeMeasure α T (Ioc 0 (n + 1 : ℝ))) =
        fun n : ℕ ↦ ENNReal.ofReal (phaseTypeCDF α T (n + 1 : ℝ)) :=
      funext fun n ↦ phaseTypeMeasure_Ioc_zero_ennreal hα hT (by positivity)
    rw [hfun, ← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp
      ((tendsto_phaseTypeCDF_atTop hα hT).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hIoi_one : phaseTypeMeasure α T (Ioi 0) = 1 := tendsto_nhds_unique hlim_meas hlim_cdf
  rw [huniv, measure_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases hx2 with rfl | hx2; exacts [lt_irrefl 0 hx1, lt_asymm hx1 hx2])
    ((measurableSet_singleton 0).union measurableSet_Ioi),
    measure_union (by simp) measurableSet_Ioi, phaseTypeMeasure_Iio_zero,
    phaseTypeMeasure_singleton_zero, hIoi_one]; simp

/-- For every phase-type initial vector `α` and subgenerator `T`, `phaseTypeMeasure α T` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_phaseTypeMeasure {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) :
    IsProbabilityMeasure (phaseTypeMeasure α T) := ⟨phaseTypeMeasure_univ hα hT⟩

private lemma setIntegral_Ici_phaseTypeMeasure {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) (g : ℝ → ℝ) :
    ∫ t in Ici (0 : ℝ), g t ∂(phaseTypeMeasure α T) =
      ∫ t in Ioi (0 : ℝ), phaseTypePDF α T t * g t := by
  have hae_set : Ioi (0 : ℝ) =ᵐ[phaseTypeMeasure α T] Ici (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le Ioi_ae_eq_Ici
  rw [← Measure.restrict_congr_set hae_set,
    phaseTypeMeasure_def, restrict_withDensity measurableSet_Ioi]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (Ici (0 : ℝ)).indicator (phaseTypePDF α T) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.le)]
    exact phaseTypePDF_nonneg hα hT ht.le
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
    ((continuous_phaseTypePDF α T).measurable.indicator measurableSet_Ici).aemeasurable hnn g]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.le)]

end PhaseTypeMeasure

/-! ### 5. Matrix resolvent, Laplace–Stieltjes transform, and signed moment derivatives -/

section ResolventAndLaplace

private lemma tendsto_sum_atTop {κ : Type*} (S : Finset κ) (f : κ → ℕ → ℝ) (L : κ → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix resolvent $R(s) = (s I - T)^{-1}$ of a phase-type subgenerator $T$. -/
noncomputable def phaseTypeResolvent (T : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  (s • (1 : Matrix ι ι ℝ) - T)⁻¹

/-- Definitional expansion of `PaperLib.ProbabilityTheory.phaseTypeResolvent`. -/
theorem phaseTypeResolvent_def (T : Matrix ι ι ℝ) (s : ℝ) :
    phaseTypeResolvent T s = (s • (1 : Matrix ι ι ℝ) - T)⁻¹ := by rfl

private lemma isUnit_of_mulVec_eq_zero (A : Matrix ι ι ℝ)
    (hinj : ∀ v : ι → ℝ, A *ᵥ v = 0 → v = 0) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦
    sub_eq_zero.mp (hinj (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))

/-- For every phase-type subgenerator `T` and every `s ≥ 0`, `s • 1 - T` is a unit. -/
theorem isUnit_smul_one_sub {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) {s : ℝ}
    (hs : 0 ≤ s) : IsUnit (s • (1 : Matrix ι ι ℝ) - T) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simpa using hT.isUnit.neg
  · refine isUnit_of_mulVec_eq_zero _ fun v hv ↦ ?_
    by_contra hv0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
      ⟨j₀, Finset.mem_univ j₀⟩
    have hvi₀ : 0 < |v i₀| := (abs_pos.mpr hj₀).trans_le (hmax j₀ (Finset.mem_univ j₀))
    let A : Matrix ι ι ℝ := s • (1 : Matrix ι ι ℝ) - T
    have hrow0 : A i₀ i₀ * v i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j = 0 := by
      have hi := congr_fun hv i₀
      simpa [A, Matrix.mulVec, dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] using hi
    have hle_sum : |A i₀ i₀| * |v i₀| ≤ (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| := by
      rw [← abs_mul, eq_neg_of_add_eq_zero_left hrow0, abs_neg, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
    have hdiag_le : |A i₀ i₀| ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| :=
      le_of_mul_le_mul_right hle_sum hvi₀
    have hdiag_val : |A i₀ i₀| = s - T i₀ i₀ := by
      have hd : 0 < s - T i₀ i₀ := by linarith [hT.diag_neg i₀]
      simp [A, abs_of_pos hd]
    have hoff_val : ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| = ∑ j ∈ Finset.univ.erase i₀, T i₀ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [A, hne, abs_of_nonneg (hT.offDiag hne)]
    have hsum_le : ∑ j ∈ Finset.univ.erase i₀, T i₀ j ≤ -T i₀ i₀ := by
      have hrow := hT.row_sum_nonpos i₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow; linarith
    linarith

/-- Right inverse identity `(s • 1 - T) * phaseTypeResolvent T s = 1` for `s ≥ 0`. -/
theorem smul_one_sub_mul_phaseTypeResolvent {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 ≤ s) :
    (s • (1 : Matrix ι ι ℝ) - T) * phaseTypeResolvent T s = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub hT hs))

/-- Left inverse identity `phaseTypeResolvent T s * (s • 1 - T) = 1` for `s ≥ 0`. -/
theorem phaseTypeResolvent_mul_smul_one_sub {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 ≤ s) :
    phaseTypeResolvent T s * (s • (1 : Matrix ι ι ℝ) - T) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub hT hs))

/-- At `s = 0`, `phaseTypeResolvent T 0 = -T⁻¹`. -/
theorem phaseTypeResolvent_zero (T : Matrix ι ι ℝ) :
    phaseTypeResolvent T 0 = -T⁻¹ := by
  rw [phaseTypeResolvent_def, zero_smul, zero_sub]
  by_cases hT : IsUnit T
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT)]
  · have hneg : ¬ IsUnit (-T) := fun h ↦ hT (by simpa using h.neg)
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ hneg, Ring.inverse_non_unit _ hT, neg_zero]

/-- Action of the resolvent on the exit rate vector:
`phaseTypeResolvent T s *ᵥ phaseTypeExitRate T + s • (phaseTypeResolvent T s *ᵥ 1) = 1`. -/
theorem phaseTypeResolvent_mulVec_exitRate {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 ≤ s) :
    phaseTypeResolvent T s *ᵥ phaseTypeExitRate T +
      s • (phaseTypeResolvent T s *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  have hvec : (s • (1 : Matrix ι ι ℝ) - T) *ᵥ (fun _ ↦ (1 : ℝ)) =
      phaseTypeExitRate T + s • fun _ ↦ (1 : ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hexit := mulVec_one_add_phaseTypeExitRate T
    ext i; have hi := congr_fun hexit i; simp at hi ⊢; linarith
  calc phaseTypeResolvent T s *ᵥ phaseTypeExitRate T +
        s • (phaseTypeResolvent T s *ᵥ fun _ ↦ (1 : ℝ))
      = phaseTypeResolvent T s *ᵥ (phaseTypeExitRate T + s • fun _ ↦ (1 : ℝ)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    _ = (phaseTypeResolvent T s * (s • (1 : Matrix ι ι ℝ) - T)) *ᵥ fun _ ↦ (1 : ℝ) := by
        rw [← hvec, Matrix.mulVec_mulVec]
    _ = fun _ ↦ 1 := by
        rw [phaseTypeResolvent_mul_smul_one_sub hT hs, Matrix.one_mulVec]

open scoped Matrix.Norms.Operator in
private lemma continuousAt_phaseTypeResolvent {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (phaseTypeResolvent T) s := by
  have hfun : phaseTypeResolvent T = fun u : ℝ ↦ Ring.inverse (u • (1 : Matrix ι ι ℝ) - T) :=
    funext fun u ↦ Matrix.nonsing_inv_eq_ringInverse _
  rw [hfun]
  have hlin : Continuous (fun u : ℝ ↦ u • (1 : Matrix ι ι ℝ) - T) :=
    (continuous_id.smul continuous_const).sub continuous_const
  exact (NormedRing.inverse_continuousAt (isUnit_smul_one_sub hT hs).unit).tendsto.comp
    (hlin.tendsto s)

open scoped Matrix.Norms.Operator in
/-- Derivative of the matrix resolvent on `(0, ∞)`:
$\frac{\mathrm{d}}{\mathrm{d}s} R(s) = -R(s)^2$. -/
theorem hasDerivAt_phaseTypeResolvent {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (phaseTypeResolvent T) (-(phaseTypeResolvent T s ^ 2)) s := by
  have hcont_at := continuousAt_phaseTypeResolvent hT hs.le
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  have hlim_prod : Tendsto (fun u : ℝ ↦ -(phaseTypeResolvent T u * phaseTypeResolvent T s))
      (𝓝[≠] s) (𝓝 (-(phaseTypeResolvent T s ^ 2))) := by
    rw [sq]
    exact (hcont_at.tendsto.mono_left nhdsWithin_le_nhds |>.mul tendsto_const_nhds).neg
  refine hlim_prod.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs), self_mem_nhdsWithin] with u (hu : 0 < u) hne
  have hsub_ne : u - s ≠ 0 := sub_ne_zero.mpr hne
  have hid1 : phaseTypeResolvent T u * (u • (1 : Matrix ι ι ℝ) - T) = 1 :=
    phaseTypeResolvent_mul_smul_one_sub hT hu.le
  have hid2 : (s • (1 : Matrix ι ι ℝ) - T) * phaseTypeResolvent T s = 1 :=
    smul_one_sub_mul_phaseTypeResolvent hT hs.le
  have hdiff : phaseTypeResolvent T u - phaseTypeResolvent T s =
      (-(u - s)) • (phaseTypeResolvent T u * phaseTypeResolvent T s) := by
    calc phaseTypeResolvent T u - phaseTypeResolvent T s
        = phaseTypeResolvent T u * ((s • (1 : Matrix ι ι ℝ) - T) * phaseTypeResolvent T s) -
            (phaseTypeResolvent T u * (u • (1 : Matrix ι ι ℝ) - T)) * phaseTypeResolvent T s := by
          rw [hid1, hid2, Matrix.mul_one, Matrix.one_mul]
      _ = phaseTypeResolvent T u * (((s - u) • (1 : Matrix ι ι ℝ)) * phaseTypeResolvent T s) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
          congr 2; ext i j; simp; ring
      _ = (-(u - s)) • (phaseTypeResolvent T u * phaseTypeResolvent T s) := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]; congr 1; ring
  rw [slope_def_module, hdiff, smul_smul, mul_neg, inv_mul_cancel₀ hsub_ne, neg_one_smul]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_phaseTypeResolvent_pow_succ {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ phaseTypeResolvent T u ^ (n + 1))
      (-(((n + 1 : ℝ)) • (phaseTypeResolvent T s ^ (n + 2)))) s := by
  induction n with
  | zero => simpa [pow_one, sq] using hasDerivAt_phaseTypeResolvent hT hs
  | succ n ih =>
    have hpow : (fun u : ℝ ↦ phaseTypeResolvent T u ^ (n + 2)) =
        fun u : ℝ ↦ phaseTypeResolvent T u ^ (n + 1) * phaseTypeResolvent T u :=
      funext fun u ↦ pow_succ _ _
    rw [hpow]
    have hderiv_eq :
        -(((n + 1 : ℝ)) • phaseTypeResolvent T s ^ (n + 2)) * phaseTypeResolvent T s +
          phaseTypeResolvent T s ^ (n + 1) * (-(phaseTypeResolvent T s ^ 2)) =
        -((((n + 1 : ℕ) : ℝ) + 1) • phaseTypeResolvent T s ^ (n + 1 + 2)) := by
      have he1 : n + 2 + 1 = n + 1 + 2 := by omega
      rw [neg_mul, Matrix.smul_mul, ← pow_succ, he1, mul_neg, ← pow_add, ← neg_add]
      congr 1
      calc ((n + 1 : ℝ)) • phaseTypeResolvent T s ^ (n + 1 + 2) +
              phaseTypeResolvent T s ^ (n + 1 + 2)
          = ((n + 1 : ℝ)) • phaseTypeResolvent T s ^ (n + 1 + 2) +
              (1 : ℝ) • phaseTypeResolvent T s ^ (n + 1 + 2) := by rw [one_smul]
        _ = (((n + 1 : ℕ) : ℝ) + 1) • phaseTypeResolvent T s ^ (n + 1 + 2) := by
            rw [← add_smul]; push_cast; rfl
    exact hderiv_eq ▸ ih.mul (hasDerivAt_phaseTypeResolvent hT hs)

private lemma matrixIntervalIntegral_exp_damped_eq {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Matrix.matrixIntervalIntegral
        (fun u ↦ Real.exp (-(s * u)) • NormedSpace.exp (u • T)) 0 t =
      (1 - Real.exp (-(s * t)) • NormedSpace.exp (t • T)) * phaseTypeResolvent T s := by
  let B : Matrix ι ι ℝ := T - s • (1 : Matrix ι ι ℝ)
  have hexpB (u : ℝ) : NormedSpace.exp (u • B) =
      Real.exp (-(s * u)) • NormedSpace.exp (u • T) := by
    have hsplit : u • B = (-(s * u)) • (1 : Matrix ι ι ℝ) + u • T := by
      ext i j; simp [B]; ring
    have hcomm : Commute ((-(s * u)) • (1 : Matrix ι ι ℝ)) (u • T) :=
      (Commute.one_left (u • T)).smul_left _
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hftc := Matrix.exp_smul_sub_eq_matrixIntervalIntegral B 0 t
  rw [zero_smul, NormedSpace.exp_zero, hexpB t,
    Matrix.matrixIntervalIntegral_mul_const B fun i k ↦
      Matrix.intervalIntegrable_apply_of_continuous (Matrix.continuous_exp_smul B) 0 t i k] at hftc
  have hB_inv : B * phaseTypeResolvent T s = -1 := by
    have hneg : B = -(s • (1 : Matrix ι ι ℝ) - T) := by ext i j; simp [B]
    rw [hneg, Matrix.neg_mul, smul_one_sub_mul_phaseTypeResolvent hT hs.le]
  calc Matrix.matrixIntervalIntegral
        (fun u ↦ Real.exp (-(s * u)) • NormedSpace.exp (u • T)) 0 t
      = Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 t := by
        simp_rw [hexpB]
    _ = -((Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 t * B) *
          phaseTypeResolvent T s) := by
        conv_lhs => rw [← Matrix.mul_one
          (Matrix.matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • B)) 0 t)]
        rw [← neg_neg (1 : Matrix ι ι ℝ), ← hB_inv, Matrix.mul_neg, Matrix.mul_assoc]
    _ = (1 - Real.exp (-(s * t)) • NormedSpace.exp (t • T)) * phaseTypeResolvent T s := by
        rw [← hftc, ← Matrix.neg_mul, neg_sub]

private lemma tendsto_damped_exp_smul_atTop {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦
        ((1 : Matrix ι ι ℝ) - Real.exp (-(s * (n + 1 : ℝ))) •
          NormedSpace.exp ((n + 1 : ℝ) • T)) * phaseTypeResolvent T s)
      atTop (𝓝 (phaseTypeResolvent T s)) := by
  have hdecay : Tendsto
      (fun n : ℕ ↦ Real.exp (-(s * (n + 1 : ℝ))) • NormedSpace.exp ((n + 1 : ℝ) • T))
      atTop (𝓝 (0 : Matrix ι ι ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(s * (n + 1 : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hs
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun n ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg (Real.exp_nonneg _)
          (exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT (by positivity) i j))
      (Eventually.of_forall fun n ↦ ?_)
    have hle1 : NormedSpace.exp ((n + 1 : ℝ) • T) i j ≤ 1 :=
      (Finset.single_le_sum (fun l _ ↦ exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator
        hT (by positivity) i l) (Finset.mem_univ j)).trans
        (sum_exp_smul_row_le_one_of_isPhaseTypeSubgenerator hT (by positivity) i)
    rw [Matrix.smul_apply, smul_eq_mul]
    simpa using mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)
  simpa using ((tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))).sub hdecay).mul
    (tendsto_const_nhds (x := phaseTypeResolvent T s))

/-- Every entry of the resolvent `phaseTypeResolvent T s = (s • 1 - T)⁻¹` is nonnegative for
`s ≥ 0`. -/
theorem phaseTypeResolvent_apply_nonneg {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T)
    {s : ℝ} (hs : 0 ≤ s) (i j : ι) : 0 ≤ phaseTypeResolvent T s i j := by
  have hpos : ∀ {u : ℝ}, 0 < u → 0 ≤ phaseTypeResolvent T u i j := fun {u} hu ↦ by
    have hlim :=
      (continuous_apply_apply i j).tendsto _ |>.comp (tendsto_damped_exp_smul_atTop hT hu)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hrew : ((1 - Real.exp (-(u * (n + 1 : ℝ))) •
          NormedSpace.exp ((n + 1 : ℝ) • T)) * phaseTypeResolvent T u) i j =
        Matrix.matrixIntervalIntegral
          (fun v ↦ Real.exp (-(u * v)) • NormedSpace.exp (v • T)) 0 (n + 1 : ℝ) i j := by
      rw [matrixIntervalIntegral_exp_damped_eq hT hu (n + 1 : ℝ)]
    change 0 ≤ ((1 - Real.exp (-(u * (n + 1 : ℝ))) •
      NormedSpace.exp ((n + 1 : ℝ) • T)) * phaseTypeResolvent T u) i j
    rw [hrew]
    exact Matrix.matrixIntervalIntegral_apply_nonneg (by positivity) fun v hv ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.exp_nonneg _)
        (exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT hv.1 i j)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hcont := (continuous_apply_apply i j).continuousAt.comp
      (continuousAt_phaseTypeResolvent hT le_rfl)
    have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ge_of_tendsto (hcont.tendsto.comp hseq)
      (Eventually.of_forall fun n ↦ hpos (by positivity))
  · exact hpos hs_pos

/-- For any phase-type subgenerator `T`, the Green potential matrix `(-T)⁻¹` is entrywise
nonnegative. -/
theorem IsPhaseTypeSubgenerator.inv_neg_isEntrywiseNonneg {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) : ((-T)⁻¹).IsEntrywiseNonneg := by
  intro i j
  simpa [phaseTypeResolvent_def] using phaseTypeResolvent_apply_nonneg hT le_rfl i j

/-- **Laplace–Stieltjes transform of a phase-type law**: for `s ≥ 0`,
$L_\mu(s) = \sum_{i, j} \alpha_i (s I - T)^{-1}_{ij} t_0(j)$. -/
theorem laplaceStieltjes_phaseTypeMeasure {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) {s : ℝ} (hs : 0 ≤ s) :
    laplaceStieltjes (phaseTypeMeasure α T) s =
      ∑ i, ∑ j, α i * phaseTypeResolvent T s i j * phaseTypeExitRate T j := by
  let _ := isProbabilityMeasure_phaseTypeMeasure hα hT
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [laplaceStieltjes_zero (phaseTypeMeasure_Iio_zero α T)]
    have hvec := phaseTypeResolvent_mulVec_exitRate hT le_rfl
    simp only [zero_smul, add_zero] at hvec
    calc (1 : ℝ) = ∑ i, α i * 1 := by simp [hα.sum_eq_one]
      _ = ∑ i, α i * (phaseTypeResolvent T 0 *ᵥ phaseTypeExitRate T) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [congr_fun hvec i]
      _ = ∑ i, ∑ j, α i * phaseTypeResolvent T 0 i j * phaseTypeExitRate T j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · have hint_Ioi :
        IntegrableOn (fun t : ℝ ↦ phaseTypePDF α T t * Real.exp (-(s * t))) (Ioi 0) := by
      have hint_meas := integrableOn_exp_neg_Ici (phaseTypeMeasure α T) hs
      rw [IntegrableOn, phaseTypeMeasure_def, restrict_withDensity measurableSet_Ici] at hint_meas
      have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))]
          (Ici (0 : ℝ)).indicator (phaseTypePDF α T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        rw [indicator_of_mem ht]; exact phaseTypePDF_nonneg hα hT ht
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
        ((continuous_phaseTypePDF α T).measurable.indicator measurableSet_Ici).aemeasurable hnn]
        at hint_meas
      have hint_sub : IntegrableOn
          (fun t : ℝ ↦ (Ici (0 : ℝ)).indicator (phaseTypePDF α T) t * Real.exp (-(s * t)))
          (Ioi 0) :=
        hint_meas.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
      refine hint_sub.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      simp [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht.le)]
    have hlim_int : Tendsto
        (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(n + 1 : ℝ), phaseTypePDF α T t * Real.exp (-(s * t)))
        atTop (𝓝 (laplaceStieltjes (phaseTypeMeasure α T) s)) := by
      rw [laplaceStieltjes_def, setIntegral_Ici_phaseTypeMeasure hα hT
        fun t ↦ Real.exp (-(s * t))]
      have ht := tendsto_setIntegral_of_monotone
        (fun n : ℕ ↦ measurableSet_Ioc (a := (0 : ℝ)) (b := n + 1))
        (fun m n hmn ↦ Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1))
        (Ioi_zero_eq_iUnion_Ioc ▸ hint_Ioi)
      rw [← Ioi_zero_eq_iUnion_Ioc] at ht
      refine ht.congr fun n ↦ ?_
      rw [intervalIntegral.integral_of_le (by positivity)]
    have hlim_mat := tendsto_damped_exp_smul_atTop hT hs_pos
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(n + 1 : ℝ), phaseTypePDF α T t * Real.exp (-(s * t)))
        atTop (𝓝 (∑ i, ∑ j, α i * phaseTypeResolvent T s i j * phaseTypeExitRate T j)) := by
      have hrew (n : ℕ) :
          ∫ t in (0 : ℝ)..(n + 1 : ℝ), phaseTypePDF α T t * Real.exp (-(s * t)) =
            ∑ i, ∑ j, α i * (((1 : Matrix ι ι ℝ) - Real.exp (-(s * (n + 1 : ℝ))) •
              NormedSpace.exp ((n + 1 : ℝ) • T)) * phaseTypeResolvent T s) i j *
              phaseTypeExitRate T j := by
        rw [← matrixIntervalIntegral_exp_damped_eq hT hs_pos (n + 1 : ℝ)]
        have hcont_ij (i j : ι) : Continuous
            (fun u ↦ α i * (Real.exp (-(s * u)) * NormedSpace.exp (u • T) i j) *
              phaseTypeExitRate T j) :=
          (continuous_const.mul ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).mul
            ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul T)))).mul
            continuous_const
        have h1 : (fun u : ℝ ↦ phaseTypePDF α T u * Real.exp (-(s * u))) = fun u : ℝ ↦
            ∑ i : ι, ∑ j : ι,
              α i * (Real.exp (-(s * u)) * NormedSpace.exp (u • T) i j) *
                phaseTypeExitRate T j := by
          funext u; simp only [phaseTypePDF_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, intervalIntegral.integral_finsetSum
            (f := fun i u ↦ ∑ j : ι, α i * (Real.exp (-(s * u)) *
              NormedSpace.exp (u • T) i j) * phaseTypeExitRate T j)
            (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hcont_ij i j).intervalIntegrable 0 _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum (f := fun j u ↦ α i * (Real.exp (-(s * u)) *
              NormedSpace.exp (u • T) i j) * phaseTypeExitRate T j)
            (fun j _ ↦ (hcont_ij i j).intervalIntegrable 0 _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; rfl
      simp_rw [hrew]
      refine tendsto_sum_atTop Finset.univ _ _ fun i _ ↦
        tendsto_sum_atTop Finset.univ _ _ fun j _ ↦
          (tendsto_const_nhds.mul ((continuous_apply_apply i j).tendsto _ |>.comp hlim_mat)).mul
            tendsto_const_nhds
    exact tendsto_nhds_unique hlim_int hlim_rhs

private lemma iteratedDeriv_phaseTypeResolvent_sum {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (hT : IsPhaseTypeSubgenerator T) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv n
        (fun u : ℝ ↦ ∑ i, ∑ j, α i * phaseTypeResolvent T u i j * phaseTypeExitRate T j) s =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) *
        ∑ i, ∑ j, α i * (phaseTypeResolvent T s ^ (n + 1)) i j * phaseTypeExitRate T j := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n
        (fun u : ℝ ↦ ∑ i, ∑ j, α i * phaseTypeResolvent T u i j * phaseTypeExitRate T j) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) *
          ∑ i, ∑ j, α i * (phaseTypeResolvent T u ^ (n + 1)) i j * phaseTypeExitRate T j := by
      filter_upwards [Ioi_mem_nhds hs] with u hu using ih hu
    have hderiv_pow (i j : ι) :
        HasDerivAt (fun u : ℝ ↦ (phaseTypeResolvent T u ^ (n + 1)) i j)
          ((-(((n + 1 : ℝ)) • (phaseTypeResolvent T s ^ (n + 2)))) i j) s :=
      HasFDerivAtFilter.of_isLittleOTVS
        (((hasDerivAt_phaseTypeResolvent_pow_succ hT n hs).isLittleOTVS.proj i).proj j)
    have hderiv_sum :
        HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) *
            ∑ i, ∑ j, α i * (phaseTypeResolvent T u ^ (n + 1)) i j * phaseTypeExitRate T j)
          ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
            ∑ i, ∑ j, α i * ((-(((n + 1 : ℝ)) • (phaseTypeResolvent T s ^ (n + 2)))) i j) *
              phaseTypeExitRate T j) s := by
      simpa using (HasDerivAt.sum fun i _ ↦ HasDerivAt.sum fun j _ ↦
        ((hderiv_pow i j).const_mul (α i)).mul_const (phaseTypeExitRate T j)).const_mul
        ((-1 : ℝ) ^ n * (n.factorial : ℝ))
    rw [heq.deriv_eq, hderiv_sum.deriv]
    have hpull : ∑ i, ∑ j, α i * ((-(((n + 1 : ℝ)) • (phaseTypeResolvent T s ^ (n + 2)))) i j) *
          phaseTypeExitRate T j =
        -((n + 1 : ℝ) * ∑ i, ∑ j, α i * (phaseTypeResolvent T s ^ (n + 2)) i j *
          phaseTypeExitRate T j) := by
      have hterm (i j : ι) : α i * ((-(((n + 1 : ℝ)) • (phaseTypeResolvent T s ^ (n + 2)))) i j) *
          phaseTypeExitRate T j =
          -((n + 1 : ℝ) * (α i * (phaseTypeResolvent T s ^ (n + 2)) i j *
            phaseTypeExitRate T j)) := by
        simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hpull, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]; ring

/-- **Signed moment-transforms of a phase-type law**: for every `n : ℕ` and every `s > 0`,
$L_{\mu, n}(s) = n!\,\sum_{i, j} \alpha_i ((s I - T)^{-(n+1)})_{ij} t_0(j)$. -/
theorem laplaceStieltjesDeriv_phaseTypeMeasure {α : ι → ℝ} (hα : IsPhaseTypeInit α)
    {T : Matrix ι ι ℝ} (hT : IsPhaseTypeSubgenerator T) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    laplaceStieltjesDeriv (phaseTypeMeasure α T) n s =
      (n.factorial : ℝ) *
        ∑ i, ∑ j, α i * (phaseTypeResolvent T s ^ (n + 1)) i j * phaseTypeExitRate T j := by
  let _ := isProbabilityMeasure_phaseTypeMeasure hα hT
  rw [← neg_one_pow_mul_iteratedDeriv_laplaceStieltjes (phaseTypeMeasure α T) n hs]
  have heq : laplaceStieltjes (phaseTypeMeasure α T) =ᶠ[𝓝 s]
      fun u : ℝ ↦ ∑ i, ∑ j, α i * phaseTypeResolvent T u i j * phaseTypeExitRate T j := by
    filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u) using
      laplaceStieltjes_phaseTypeMeasure hα hT hu.le
  rw [heq.iteratedDeriv_eq, iteratedDeriv_phaseTypeResolvent_sum hT n hs]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n.factorial : ℝ)) = n.factorial := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [← mul_assoc, hsign]

end ResolventAndLaplace

/-! ### 6. Canonical witnesses and sharpness counterexamples -/

section Witnesses

/-- Diagonal `k`-phase hyperexponential subgenerator on `Fin k` with exit rates `lam : Fin k → ℝ`.
-/
def hyperexpPhaseTypeSubgenerator {k : ℕ} (lam : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ -lam i

private lemma phaseTypeExitRate_hyperexpPhaseTypeSubgenerator {k : ℕ} (lam : Fin k → ℝ)
    (i : Fin k) : phaseTypeExitRate (hyperexpPhaseTypeSubgenerator lam) i = lam i := by
  rw [phaseTypeExitRate_def]; dsimp [hyperexpPhaseTypeSubgenerator]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ Matrix.diagonal_apply_ne _ hji.symm)
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp

/-- When `lam i > 0` for all `i : Fin k`, `hyperexpPhaseTypeSubgenerator lam` is a phase-type
subgenerator. -/
theorem isPhaseTypeSubgenerator_hyperexpPhaseTypeSubgenerator {k : ℕ} {lam : Fin k → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    IsPhaseTypeSubgenerator (hyperexpPhaseTypeSubgenerator lam) := by
  refine ⟨Matrix.IsMetzler.diagonal _, fun i ↦ ?_, isUnit_of_mulVec_eq_zero _ fun v hv ↦ ?_⟩
  · have h := phaseTypeExitRate_hyperexpPhaseTypeSubgenerator lam i
    rw [phaseTypeExitRate_def] at h; linarith [hlam i]
  · ext i; have hi := congr_fun hv i
    simp only [hyperexpPhaseTypeSubgenerator, Matrix.mulVec_diagonal, Pi.zero_apply, neg_mul,
      neg_eq_zero, mul_eq_zero] at hi
    exact hi.resolve_left (hlam i).ne'

private lemma smul_hyperexp_eq_diagonal {k : ℕ} (lam : Fin k → ℝ) (t : ℝ) :
    t • hyperexpPhaseTypeSubgenerator lam = Matrix.diagonal (fun i : Fin k ↦ -(lam i * t)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hyperexpPhaseTypeSubgenerator]; ring
  · simp [hyperexpPhaseTypeSubgenerator, hij]

/-- Survival function of the `k`-phase hyperexponential representation equals
`∑ i, α i * Real.exp (-(lam i * t))`. -/
theorem phaseTypeSurvival_hyperexpPhaseType {k : ℕ} (α lam : Fin k → ℝ) (t : ℝ) :
    phaseTypeSurvival α (hyperexpPhaseTypeSubgenerator lam) t =
      ∑ i, α i * Real.exp (-(lam i * t)) := by
  rw [phaseTypeSurvival_def, smul_hyperexp_eq_diagonal, Matrix.exp_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (f := fun j ↦ α i * Matrix.diagonal _ i j) i
    (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp [Real.exp_eq_exp_ℝ]

/-- Probability density of the `k`-phase hyperexponential representation equals
`∑ i, α i * lam i * Real.exp (-(lam i * t))`. -/
theorem phaseTypePDF_hyperexpPhaseType {k : ℕ} (α lam : Fin k → ℝ) (t : ℝ) :
    phaseTypePDF α (hyperexpPhaseTypeSubgenerator lam) t =
      ∑ i, α i * lam i * Real.exp (-(lam i * t)) := by
  rw [phaseTypePDF_def, smul_hyperexp_eq_diagonal, Matrix.exp_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (f := fun j ↦
      α i * Matrix.diagonal _ i j * phaseTypeExitRate (hyperexpPhaseTypeSubgenerator lam) j) i
    (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ hji.symm])
    (fun hm ↦ absurd (Finset.mem_univ i) hm),
    phaseTypeExitRate_hyperexpPhaseTypeSubgenerator]
  simp [Real.exp_eq_exp_ℝ]; ring

/-- Laplace–Stieltjes transform of the `k`-phase hyperexponential phase-type measure (`s ≥ 0`)
recovers `∑ i, α i * lam i / (s + lam i)`. -/
theorem laplaceStieltjes_phaseTypeMeasure_hyperexp {k : ℕ} {α lam : Fin k → ℝ}
    (hα : IsPhaseTypeInit α) (hlam : ∀ i, 0 < lam i) {s : ℝ} (hs : 0 ≤ s) :
    laplaceStieltjes (phaseTypeMeasure α (hyperexpPhaseTypeSubgenerator lam)) s =
      ∑ i, α i * lam i / (s + lam i) := by
  rw [laplaceStieltjes_phaseTypeMeasure hα
    (isPhaseTypeSubgenerator_hyperexpPhaseTypeSubgenerator hlam) hs]
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ (s + lam i)⁻¹
  have hprod :
      (s • (1 : Matrix (Fin k) (Fin k) ℝ) - hyperexpPhaseTypeSubgenerator lam) * R = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.mul_apply, Finset.sum_eq_single (f := fun l ↦
        (s • (1 : Matrix (Fin k) (Fin k) ℝ) - hyperexpPhaseTypeSubgenerator lam) i l * R l i) i
        (fun l _ hli ↦ by simp [R, Matrix.diagonal_apply_ne _ hli])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp only [R, hyperexpPhaseTypeSubgenerator, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, sub_neg_eq_add]
      exact mul_inv_cancel₀ (by linarith [hlam i])
    · rw [Matrix.mul_apply, Matrix.one_apply_ne hij]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [R, Matrix.diagonal_apply_ne _ hij]
      · simp [hyperexpPhaseTypeSubgenerator, Matrix.one_apply_ne (Ne.symm hli),
          Matrix.diagonal_apply_ne _ (Ne.symm hli)]
  have hinv : phaseTypeResolvent (hyperexpPhaseTypeSubgenerator lam) s = R := by
    rw [phaseTypeResolvent_def, Matrix.inv_eq_right_inv hprod]
  rw [hinv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (f := fun j ↦ α i * R i j *
      phaseTypeExitRate (hyperexpPhaseTypeSubgenerator lam) j) i
    (fun j _ hji ↦ by simp [R, Matrix.diagonal_apply_ne _ hji.symm])
    (fun hm ↦ absurd (Finset.mem_univ i) hm), phaseTypeExitRate_hyperexpPhaseTypeSubgenerator]
  simp only [R, Matrix.diagonal_apply_eq, div_eq_inv_mul]; ring

/-- Initial probability vector on `Fin 1` concentrated on the unique phase `0`. -/
def expPhaseTypeInit : Fin 1 → ℝ := fun _ ↦ 1
/-- One-state exponential phase-type subgenerator `(-lam) • 1` on `Fin 1`. -/
def expPhaseTypeSubgenerator (lam : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  -lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)
private lemma expPhaseTypeSubgenerator_eq_hyperexp (lam : ℝ) :
    expPhaseTypeSubgenerator lam = hyperexpPhaseTypeSubgenerator (fun _ : Fin 1 ↦ lam) := by
  ext i j; fin_cases i; fin_cases j; simp [expPhaseTypeSubgenerator, hyperexpPhaseTypeSubgenerator]
/-- `expPhaseTypeInit` is a valid phase-type initial vector on `Fin 1`. -/
theorem isPhaseTypeInit_expPhaseTypeInit : IsPhaseTypeInit expPhaseTypeInit :=
  ⟨fun _ ↦ zero_le_one, by simp [expPhaseTypeInit]⟩
/-- For `lam > 0`, `expPhaseTypeSubgenerator lam` is a phase-type subgenerator on `Fin 1`. -/
theorem isPhaseTypeSubgenerator_expPhaseTypeSubgenerator {lam : ℝ} (hlam : 0 < lam) :
    IsPhaseTypeSubgenerator (expPhaseTypeSubgenerator lam) := by
  rw [expPhaseTypeSubgenerator_eq_hyperexp]
  exact isPhaseTypeSubgenerator_hyperexpPhaseTypeSubgenerator fun _ ↦ hlam
/-- Exit rate of `expPhaseTypeSubgenerator lam` equals `lam`. -/
theorem phaseTypeExitRate_expPhaseTypeSubgenerator (lam : ℝ) (i : Fin 1) :
    phaseTypeExitRate (expPhaseTypeSubgenerator lam) i = lam := by
  rw [expPhaseTypeSubgenerator_eq_hyperexp]
  exact phaseTypeExitRate_hyperexpPhaseTypeSubgenerator (fun _ ↦ lam) i
/-- Survival function of the `Fin 1` exponential representation equals `Real.exp (-(lam * t))`. -/
theorem phaseTypeSurvival_expPhaseType (lam t : ℝ) :
    phaseTypeSurvival expPhaseTypeInit (expPhaseTypeSubgenerator lam) t =
      Real.exp (-(lam * t)) := by
  rw [expPhaseTypeSubgenerator_eq_hyperexp, phaseTypeSurvival_hyperexpPhaseType]
  simp [expPhaseTypeInit]
/-- Probability density of the `Fin 1` exponential representation equals
`lam * Real.exp (-(lam * t))`. -/
theorem phaseTypePDF_expPhaseType (lam t : ℝ) :
    phaseTypePDF expPhaseTypeInit (expPhaseTypeSubgenerator lam) t =
      lam * Real.exp (-(lam * t)) := by
  rw [expPhaseTypeSubgenerator_eq_hyperexp, phaseTypePDF_hyperexpPhaseType]
  simp [expPhaseTypeInit]
/-- Laplace–Stieltjes transform of the `Fin 1` exponential phase-type measure (`lam > 0`, `s ≥ 0`)
recovers `lam / (s + lam)`. -/
theorem laplaceStieltjes_phaseTypeMeasure_exp {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    laplaceStieltjes (phaseTypeMeasure expPhaseTypeInit (expPhaseTypeSubgenerator lam)) s =
      lam / (s + lam) := by
  rw [expPhaseTypeSubgenerator_eq_hyperexp,
    laplaceStieltjes_phaseTypeMeasure_hyperexp isPhaseTypeInit_expPhaseTypeInit (fun _ ↦ hlam) hs]
  simp [expPhaseTypeInit]
/-- Initial probability vector on `Fin k` starting in phase `0`. -/
def erlangPhaseTypeInit (k : ℕ) (i : Fin k) : ℝ :=
  if i.val = 0 then 1 else 0
/-- Bidiagonal `k`-phase Erlang subgenerator on `Fin k` with `-lam` on the diagonal and `+lam` on
the superdiagonal. -/
def erlangPhaseTypeSubgenerator (k : ℕ) (lam : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then -lam else if i.val + 1 = j.val then lam else 0
/-- For `1 ≤ k`, `erlangPhaseTypeInit k` is a phase-type initial vector on `Fin k`. -/
theorem isPhaseTypeInit_erlangPhaseTypeInit {k : ℕ} (hk : 1 ≤ k) :
    IsPhaseTypeInit (erlangPhaseTypeInit k) := by
  refine ⟨fun i ↦ by dsimp [erlangPhaseTypeInit]; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single ⟨0, hk⟩ (fun i _ hne ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  · simp [erlangPhaseTypeInit]
  · simp [erlangPhaseTypeInit, show i.val ≠ 0 from fun h0 ↦ hne (Fin.ext h0)]
private lemma erlang_row_mul_sum (k : ℕ) (lam : ℝ) (f : Fin k → ℝ) (i : Fin k) :
    ∑ j : Fin k, erlangPhaseTypeSubgenerator k lam i j * f j =
      -lam * f i + if h : i.val + 1 < k then lam * f ⟨i.val + 1, h⟩ else 0 := by
  have h1 : ∀ j : Fin k, erlangPhaseTypeSubgenerator k lam i j * f j =
      (if i = j then -lam * f i else 0) + (if i.val + 1 = j.val then lam * f j else 0) := by
    intro j; by_cases hij : i = j
    · subst hij; simp [erlangPhaseTypeSubgenerator]
    · by_cases hs : i.val + 1 = j.val <;> simp [erlangPhaseTypeSubgenerator, hij, hs]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1; split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩ (fun j _ hj ↦ ite_eq_right fun heq ↦
      hj (Fin.ext (by dsimp; omega))) (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun heq ↦ h (by omega)
/-- For `lam > 0`, `erlangPhaseTypeSubgenerator k lam` is a phase-type subgenerator on `Fin k`. -/
theorem isPhaseTypeSubgenerator_erlangPhaseTypeSubgenerator {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsPhaseTypeSubgenerator (erlangPhaseTypeSubgenerator k lam) := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_,
    isUnit_of_mulVec_eq_zero _ fun v hv ↦ ?_⟩
  · simp [erlangPhaseTypeSubgenerator, hij]; split_ifs <;> linarith
  · have hrow := erlang_row_mul_sum k lam (fun _ ↦ 1) i
    simp only [mul_one] at hrow; rw [hrow]; split_ifs <;> linarith
  · have hback : ∀ m : ℕ, m < k → ∀ i : Fin k, i.val = k - 1 - m → v i = 0 := by
      intro m; induction m with
      | zero =>
        intro hm i hi
        have hrow := congr_fun hv i
        simp only [Matrix.mulVec, dotProduct, erlang_row_mul_sum, Pi.zero_apply] at hrow
        rw [dite_eq_right (by omega), add_zero, neg_mul, neg_eq_zero, mul_eq_zero] at hrow
        exact hrow.resolve_left hlam.ne'
      | succ m ih =>
        intro hm i hi
        have hlt : i.val + 1 < k := by omega
        have hvi' : v ⟨i.val + 1, hlt⟩ = 0 := ih (by omega) ⟨i.val + 1, hlt⟩ (by dsimp; omega)
        have hrow := congr_fun hv i
        simp only [Matrix.mulVec, dotProduct, erlang_row_mul_sum, Pi.zero_apply] at hrow
        rw [dite_eq_left hlt, hvi', mul_zero, add_zero, neg_mul, neg_eq_zero, mul_eq_zero] at hrow
        exact hrow.resolve_left hlam.ne'
    ext i; exact hback (k - 1 - i.val) (by omega) i (by omega)

/-- Exit rate of `erlangPhaseTypeSubgenerator k lam` is `lam` at the last phase `k - 1` and `0`
elsewhere. -/
theorem phaseTypeExitRate_erlangPhaseTypeSubgenerator (k : ℕ) (lam : ℝ) (i : Fin k) :
    phaseTypeExitRate (erlangPhaseTypeSubgenerator k lam) i =
      if i.val + 1 = k then lam else 0 := by
  have hrow := erlang_row_mul_sum k lam (fun _ ↦ 1) i
  simp only [mul_one] at hrow; rw [phaseTypeExitRate_def, hrow]
  by_cases hlast : i.val + 1 = k
  · rw [dite_eq_right (by omega)]; simp [hlast]
  · rw [dite_eq_left (by omega)]; simp [hlast]

/-- Closed-form upper-triangular resolvent entries of the `k`-phase Erlang subgenerator. -/
theorem phaseTypeResolvent_erlangPhaseTypeSubgenerator {k : ℕ} {lam s : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (i j : Fin k) :
    phaseTypeResolvent (erlangPhaseTypeSubgenerator k lam) s i j =
      if i.val ≤ j.val then lam ^ (j.val - i.val) / (s + lam) ^ (j.val - i.val + 1) else 0 := by
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b ↦
    if a.val ≤ b.val then lam ^ (b.val - a.val) / (s + lam) ^ (b.val - a.val + 1) else 0
  have hslam : s + lam ≠ 0 := by linarith
  have hsuper_zero (a b : Fin k) (hnot : ¬ a.val + 1 ≤ b.val) :
      (if h : a.val + 1 < k then lam * R ⟨a.val + 1, h⟩ b else 0) = 0 := by
    split_ifs with h
    · have hnot' : ¬ (⟨a.val + 1, h⟩ : Fin k).val ≤ b.val := by dsimp; omega
      simp only [R, Matrix.of_apply, hnot', ↓reduceIte, mul_zero]
    · rfl
  have hprod :
      (s • (1 : Matrix (Fin k) (Fin k) ℝ) - erlangPhaseTypeSubgenerator k lam) * R = 1 := by
    ext a b
    have hrow : ∑ c : Fin k,
        (s • (1 : Matrix (Fin k) (Fin k) ℝ) - erlangPhaseTypeSubgenerator k lam) a c * R c b =
        (s + lam) * R a b - if h : a.val + 1 < k then lam * R ⟨a.val + 1, h⟩ b else 0 := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum, erlang_row_mul_sum]
      rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm])
        (fun hm ↦ absurd (Finset.mem_univ a) hm)]
      simp only [Matrix.one_apply_eq]; ring
    rw [Matrix.mul_apply, hrow]
    by_cases hab : a = b
    · subst hab; rw [hsuper_zero a a (by omega), sub_zero, Matrix.one_apply_eq]
      simp only [R, Matrix.of_apply, le_refl, ↓reduceIte, tsub_self, pow_zero, zero_add, pow_one]
      exact mul_div_cancel₀ 1 hslam
    · have hval_ne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      rw [Matrix.one_apply_ne hab]
      by_cases hle : a.val ≤ b.val
      · have hlt : a.val + 1 < k := by omega
        have hle' : (⟨a.val + 1, hlt⟩ : Fin k).val ≤ b.val := by dsimp; omega
        have hsub : b.val - a.val = (b.val - (⟨a.val + 1, hlt⟩ : Fin k).val) + 1 := by dsimp; omega
        rw [dite_eq_left hlt]; simp only [R, Matrix.of_apply, hle, hle', ↓reduceIte, hsub, pow_succ]
        field_simp [hslam]; ring
      · rw [hsuper_zero a b (by omega), sub_zero]
        simp only [R, Matrix.of_apply, hle, ↓reduceIte, mul_zero]
  rw [phaseTypeResolvent_def, Matrix.inv_eq_right_inv hprod]; rfl

/-- Laplace–Stieltjes transform of the `k`-phase Erlang phase-type measure (`1 ≤ k`, `lam > 0`,
`s ≥ 0`) recovers `(lam / (s + lam)) ^ k`. -/
theorem laplaceStieltjes_phaseTypeMeasure_erlang {k : ℕ} (hk : 1 ≤ k) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 ≤ s) :
    laplaceStieltjes (phaseTypeMeasure (erlangPhaseTypeInit k)
        (erlangPhaseTypeSubgenerator k lam)) s = (lam / (s + lam)) ^ k := by
  rw [laplaceStieltjes_phaseTypeMeasure (isPhaseTypeInit_erlangPhaseTypeInit hk)
    (isPhaseTypeSubgenerator_erlangPhaseTypeSubgenerator hlam) hs,
    Finset.sum_eq_single ⟨0, hk⟩ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    · have hksub : k - 1 + 1 = k := by omega
      simp only [erlangPhaseTypeInit, ↓reduceIte, one_mul,
        phaseTypeResolvent_erlangPhaseTypeSubgenerator hlam hs, zero_le, tsub_zero, hksub,
        phaseTypeExitRate_erlangPhaseTypeSubgenerator, div_pow]
      rw [div_mul_eq_mul_div, ← pow_succ, hksub]
    · intro j _ hj; simp [phaseTypeExitRate_erlangPhaseTypeSubgenerator,
        show ¬ j.val + 1 = k from fun h ↦ hj (Fin.ext (by dsimp; omega))]
  · intro i _ hi; simp [erlangPhaseTypeInit, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]

/-- Sharpness counterexample: the zero matrix on `Fin 1` is Metzler and has nonpositive row sums,
yet is not invertible and therefore fails `IsPhaseTypeSubgenerator`. -/
theorem not_isPhaseTypeSubgenerator_zero_fin_one :
    (0 : Matrix (Fin 1) (Fin 1) ℝ).IsMetzler ∧
      (∀ i : Fin 1, ∑ j : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) i j ≤ 0) ∧
      ¬ IsUnit (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ IsPhaseTypeSubgenerator (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨Matrix.isMetzler_zero, fun _ ↦ by simp, not_isUnit_zero, fun h ↦ not_isUnit_zero h.isUnit⟩

/-- Existence counterexample showing invertibility cannot be dropped from
`IsPhaseTypeSubgenerator`. -/
theorem exists_not_isPhaseTypeSubgenerator_metzler_row_sum_nonpos :
    ∃ T : Matrix (Fin 1) (Fin 1) ℝ,
      T.IsMetzler ∧ (∀ i, ∑ j, T i j ≤ 0) ∧ ¬ IsPhaseTypeSubgenerator T :=
  ⟨0, not_isPhaseTypeSubgenerator_zero_fin_one.1,
    not_isPhaseTypeSubgenerator_zero_fin_one.2.1, not_isPhaseTypeSubgenerator_zero_fin_one.2.2.2⟩
end Witnesses
end PaperLib.ProbabilityTheory
