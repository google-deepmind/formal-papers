module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Finite-State Markov Generators, Poisson Uniformization, and Matrix Interval Integrals

Finite-state continuous-time Markov chain (CTMC) rate matrices, Poisson uniformization,
exponential semigroups, total-variation and operator-norm contractions, and entrywise matrix
interval integrals on `Matrix S S ℝ`, bridged to `Matrix.IsMetzler`,
`ProbabilityTheory.jumpRateMatrix`, `ProbabilityTheory.jumpSemigroup`,
`ProbabilityTheory.uniformizedMatrix`, `ProbabilityTheory.IsStochasticMatrix`, and
`ProbabilityTheory.IsStationaryMeasure`.

## Main declarations

* `Matrix.IsMarkovGenerator`, `Matrix.isMetzler_iff_hasNonnegOffDiag`,
  `Matrix.isMarkovGenerator_jumpRateMatrix_iff`, `Matrix.IsMarkovGenerator.jumpRateMatrix_eq`.
* `Matrix.departureRate`, `Matrix.maxDepartureRate`, `Matrix.uniformizedChain`,
  `Matrix.isStochasticMatrix_uniformizedChain`, `Matrix.uniformizedChain_eq_uniformizedMatrix`,
  `Matrix.isStationaryMeasure_uniformizedChain_iff`, `Matrix.detailedBalance_uniformizedChain_iff`.
* `Matrix.exp_add_smul`, `Matrix.hasDerivAt_exp_smul`, `Matrix.hasDerivAt_exp_smul_left`,
  `Matrix.hasSum_exp_smul_uniformizedChain`, `Matrix.hasSum_scaled_uniformizedChain`,
  `Matrix.exp_smul_jumpRateMatrix_mulVec`, `Matrix.isStochasticMatrix_exp_smul`,
  `Matrix.linfty_opNorm_exp_smul_le`, `Matrix.sum_abs_vecMul_exp_smul_sub_le`.
* `Matrix.matrixIntervalIntegral`, `Matrix.matrixIntervalIntegral_mul_const`,
  `Matrix.matrixIntervalIntegral_const_mul`, `Matrix.matrixIntervalIntegral_deriv_eq_sub`,
  `Matrix.exp_smul_sub_eq_matrixIntervalIntegral`, `Matrix.linfty_opNorm_matrixIntervalIntegral_le`.
* `Matrix.flipGeneratorFinTwo`, `Matrix.isMarkovGenerator_flipGeneratorFinTwo`,
  `Matrix.not_isMarkovGenerator_one_fin_two`,
  `Matrix.not_isMarkovGenerator_neg_flipGeneratorFinTwo`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Finite-state Markov generators -/

section MarkovGenerator
variable {S : Type*}
/-- On a real matrix, `Matrix.IsMetzler` coincides with `ProbabilityTheory.HasNonnegOffDiag`. -/
theorem isMetzler_iff_hasNonnegOffDiag (Q : Matrix S S ℝ) :
    Q.IsMetzler ↔ ProbabilityTheory.HasNonnegOffDiag Q := by
  let q : S → S → ℝ := Q
  exact ⟨fun h ↦ (ProbabilityTheory.hasNonnegOffDiag_iff (q := q)).mpr fun _ _ hij ↦ h.offDiag hij,
    fun h ↦ isMetzler_iff.mpr fun _ _ hij ↦ (ProbabilityTheory.hasNonnegOffDiag_iff (q := q)).mp h
      hij⟩
variable [Fintype S]
/-- A real square matrix `Q : Matrix S S ℝ` is a **Markov generator** (conservative Q-matrix) if it
is Metzler (nonnegative off-diagonal entries) and every row sums to `0`. -/
def IsMarkovGenerator (Q : Matrix S S ℝ) : Prop := Q.IsMetzler ∧ ∀ i, ∑ j, Q i j = 0

/-- Definitional expansion of `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_def (Q : Matrix S S ℝ) :
    Q.IsMarkovGenerator ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j = 0 := Iff.rfl

/-- `Q.IsMarkovGenerator` unfolds to Metzler off-diagonal nonnegativity and zero row sums. -/
@[simp, grind =] theorem isMarkovGenerator_iff {Q : Matrix S S ℝ} :
    Q.IsMarkovGenerator ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j = 0 := Iff.rfl

/-- Every Markov generator is a Metzler matrix. -/
theorem IsMarkovGenerator.isMetzler {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) : Q.IsMetzler :=
  hQ.1

/-- Extract off-diagonal nonnegativity `0 ≤ Q i j` (`i ≠ j`) from `Q.IsMarkovGenerator`. -/
theorem IsMarkovGenerator.offDiag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {i j : S} (hij : i ≠ j) : 0 ≤ Q i j := hQ.1.offDiag hij

/-- Every row of a Markov generator sums to `0`. -/
theorem IsMarkovGenerator.row_sum {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (i : S) :
    ∑ j, Q i j = 0 := hQ.2 i

/-- Every Markov generator annihilates constant column vectors. -/
theorem IsMarkovGenerator.mulVec_const {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (c : ℝ) :
    Q *ᵥ (fun _ ↦ c) = 0 := by ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hQ.row_sum]

/-- Diagonal entries of a Markov generator are nonpositive. -/
theorem IsMarkovGenerator.diag_nonpos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (i : S) :
    Q i i ≤ 0 := by
  classical
  have hsum : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hQ.row_sum i
  linarith [Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun j ↦ Q i j) fun _ hj ↦
    hQ.offDiag (Finset.ne_of_mem_erase hj).symm]

/-- The zero matrix is a Markov generator. -/
theorem isMarkovGenerator_zero : (0 : Matrix S S ℝ).IsMarkovGenerator :=
  ⟨isMetzler_zero, fun _ ↦ by simp⟩

/-- The sum of two Markov generators is a Markov generator. -/
theorem IsMarkovGenerator.add {Q₁ Q₂ : Matrix S S ℝ}
    (h₁ : Q₁.IsMarkovGenerator) (h₂ : Q₂.IsMarkovGenerator) : (Q₁ + Q₂).IsMarkovGenerator :=
  ⟨h₁.isMetzler.add h₂.isMetzler, fun i ↦ by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, h₁.row_sum i, h₂.row_sum i, add_zero]⟩

/-- Nonnegative scalar multiples of a Markov generator are Markov generators. -/
theorem IsMarkovGenerator.smul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {c : ℝ} (hc : 0 ≤ c) :
    (c • Q).IsMarkovGenerator := ⟨hQ.isMetzler.smul hc, fun i ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.row_sum i, mul_zero]⟩

/-- Any convex combination `(1 - s) • Q₀ + s • Q₁` (`s ∈ [0, 1]`) of Markov generators is one. -/
theorem IsMarkovGenerator.convex_comb {Q₀ Q₁ : Matrix S S ℝ} (h₀ : Q₀.IsMarkovGenerator)
    (h₁ : Q₁.IsMarkovGenerator) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - s) • Q₀ + s • Q₁).IsMarkovGenerator := (h₀.smul (sub_nonneg.mpr hs.2)).add (h₁.smul hs.1)

/-- `jumpRateMatrix q` is a `Matrix.IsMarkovGenerator` iff `q` has nonnegative off-diagonal. -/
theorem isMarkovGenerator_jumpRateMatrix_iff (q : S → S → ℝ) :
    (ProbabilityTheory.jumpRateMatrix q).IsMarkovGenerator ↔
      ProbabilityTheory.HasNonnegOffDiag q := by
  rw [isMarkovGenerator_iff, isMetzler_iff_hasNonnegOffDiag]
  have h1 := ProbabilityTheory.hasNonnegOffDiag_jumpRateMatrix_iff (q := q)
  exact ⟨fun h ↦ h1.mp h.1, fun h ↦ ⟨h1.mpr h, ProbabilityTheory.sum_jumpRateMatrix_row q⟩⟩

/-- If every row of `Q : Matrix S S ℝ` sums to `0`, then `jumpRateMatrix Q = Q`. -/
theorem jumpRateMatrix_eq_self_of_row_sum {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ j, Q i j = 0) :
    ProbabilityTheory.jumpRateMatrix Q = Q := by
  classical
  let q : S → S → ℝ := Q
  ext i j; by_cases hij : i = j
  · subst hij
    have hd := ProbabilityTheory.jumpRateMatrix_diag q i
    have hsum : Q i i + ∑ z ∈ Finset.univ.erase i, Q i z = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hrow i
    change ProbabilityTheory.jumpRateMatrix q i i = q i i; linarith
  · exact ProbabilityTheory.jumpRateMatrix_of_ne q hij

/-- Every `Matrix.IsMarkovGenerator` is a fixed point of `ProbabilityTheory.jumpRateMatrix`. -/
theorem IsMarkovGenerator.jumpRateMatrix_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    ProbabilityTheory.jumpRateMatrix Q = Q := jumpRateMatrix_eq_self_of_row_sum hQ.row_sum
end MarkovGenerator

/-! ### 2. Departure rates and uniformization -/

section DepartureAndUniformization
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Total outgoing (departure) rate `∑_{j ≠ i} Q i j` from state `i`. -/
def departureRate (Q : Matrix S S ℝ) (i : S) : ℝ := ∑ j ∈ Finset.univ.erase i, Q i j

/-- Definitional expansion of `Matrix.departureRate`. -/
theorem departureRate_def (Q : Matrix S S ℝ) (i : S) :
    departureRate Q i = ∑ j ∈ Finset.univ.erase i, Q i j := rfl

/-- `Matrix.departureRate` coincides with `ProbabilityTheory.outgoingRate`. -/
theorem departureRate_eq_outgoingRate (Q : Matrix S S ℝ) (i : S) :
    departureRate Q i = ProbabilityTheory.outgoingRate Q i :=
  (ProbabilityTheory.outgoingRate_def (Q := (Q : S → S → ℝ)) i).symm

/-- Departure rates of a Metzler matrix are nonnegative. -/
theorem departureRate_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) (i : S) :
    0 ≤ departureRate Q i :=
  Finset.sum_nonneg fun _ hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm

/-- The zero matrix has zero departure rate at every state. -/
@[simp, grind =] theorem departureRate_zero (i : S) :
    departureRate (0 : Matrix S S ℝ) i = 0 := by simp [departureRate_def]

/-- Additivity of `Matrix.departureRate`. -/
theorem departureRate_add (Q₁ Q₂ : Matrix S S ℝ) (i : S) :
    departureRate (Q₁ + Q₂) i = departureRate Q₁ i + departureRate Q₂ i := by
  simp only [departureRate_def, Matrix.add_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.departureRate`. -/
theorem departureRate_smul (c : ℝ) (Q : Matrix S S ℝ) (i : S) :
    departureRate (c • Q) i = c * departureRate Q i := by
  simp only [departureRate_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- For a matrix with zero row sums, `departureRate Q i = -Q i i`. -/
theorem departureRate_eq_neg_diag_of_row_sum {Q : Matrix S S ℝ} {i : S} (hrow : ∑ j, Q i j = 0) :
    departureRate Q i = -Q i i := by
  rw [departureRate_def]
  have h : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hrow
  linarith

/-- For a Markov generator `Q`, the departure rate at state `i` equals `-Q i i`. -/
theorem IsMarkovGenerator.departureRate_eq_neg_diag {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (i : S) : departureRate Q i = -Q i i := departureRate_eq_neg_diag_of_row_sum (hQ.row_sum i)

/-- For a Markov generator `Q`, the diagonal entry `Q i i` equals `-departureRate Q i`. -/
theorem IsMarkovGenerator.diag_eq_neg_departureRate {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (i : S) : Q i i = -departureRate Q i := by linarith [hQ.departureRate_eq_neg_diag i]

/-- Maximum departure rate `max_{i ∈ S} ∑_{j ≠ i} Q i j` on a nonempty finite state space. -/
def maxDepartureRate [Nonempty S] (Q : Matrix S S ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (departureRate Q)

/-- Definitional expansion of `Matrix.maxDepartureRate`. -/
theorem maxDepartureRate_def [Nonempty S] (Q : Matrix S S ℝ) :
    maxDepartureRate Q = Finset.univ.sup' Finset.univ_nonempty (departureRate Q) := rfl

/-- `Matrix.maxDepartureRate` coincides with `ProbabilityTheory.maxOutgoingRate`. -/
theorem maxDepartureRate_eq_maxOutgoingRate [Nonempty S] (Q : Matrix S S ℝ) :
    maxDepartureRate Q = ProbabilityTheory.maxOutgoingRate Q := by
  let q : S → S → ℝ := Q; change maxDepartureRate Q = ProbabilityTheory.maxOutgoingRate q
  rw [maxDepartureRate_def, ProbabilityTheory.maxOutgoingRate_def q]; congr 1

/-- Every state's departure rate is bounded above by `maxDepartureRate Q`. -/
theorem departureRate_le_maxDepartureRate [Nonempty S] (Q : Matrix S S ℝ) (i : S) :
    departureRate Q i ≤ maxDepartureRate Q := Finset.le_sup' (departureRate Q) (Finset.mem_univ i)

/-- Upper-bound characterization of `Matrix.maxDepartureRate`. -/
theorem maxDepartureRate_le_iff [Nonempty S] (Q : Matrix S S ℝ) (Λ : ℝ) :
    maxDepartureRate Q ≤ Λ ↔ ∀ i, departureRate Q i ≤ Λ := by simp [maxDepartureRate_def]

/-- `maxDepartureRate Q` is nonnegative for every Metzler matrix `Q`. -/
theorem maxDepartureRate_nonneg [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) :
    0 ≤ maxDepartureRate Q := by
  obtain ⟨i⟩ := ‹Nonempty S›
  exact (departureRate_nonneg hQ i).trans (departureRate_le_maxDepartureRate Q i)

/-- Some state attains `maxDepartureRate Q` on a nonempty finite state space. -/
theorem exists_departureRate_eq_maxDepartureRate [Nonempty S] (Q : Matrix S S ℝ) :
    ∃ i : S, departureRate Q i = maxDepartureRate Q := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (departureRate Q)
  exact ⟨i, hi.symm⟩

end DepartureAndUniformization

section UniformizedChain
variable {S : Type*} [DecidableEq S]
/-- Uniformized discrete-time transition matrix `P_Λ = I + Λ⁻¹ • Q` at clock rate `Λ`. -/
noncomputable def uniformizedChain (Q : Matrix S S ℝ) (Λ : ℝ) : Matrix S S ℝ :=
  (1 : Matrix S S ℝ) + Λ⁻¹ • Q

/-- Definitional expansion of `Matrix.uniformizedChain`. -/
theorem uniformizedChain_def (Q : Matrix S S ℝ) (Λ : ℝ) :
    uniformizedChain Q Λ = (1 : Matrix S S ℝ) + Λ⁻¹ • Q := rfl

/-- Entrywise evaluation of `Matrix.uniformizedChain`. -/
theorem uniformizedChain_apply (Q : Matrix S S ℝ) (Λ : ℝ) (i j : S) :
    uniformizedChain Q Λ i j = (1 : Matrix S S ℝ) i j + Λ⁻¹ * Q i j := rfl

/-- Diagonal entry of `Matrix.uniformizedChain`. -/
@[simp, grind =] theorem uniformizedChain_diag (Q : Matrix S S ℝ) (Λ : ℝ) (i : S) :
    uniformizedChain Q Λ i i = 1 + Λ⁻¹ * Q i i := by simp [uniformizedChain_apply]

/-- Off-diagonal entry of `Matrix.uniformizedChain`. -/
@[simp, grind =] theorem uniformizedChain_of_ne (Q : Matrix S S ℝ) (Λ : ℝ) {i j : S} (hij : i ≠ j) :
    uniformizedChain Q Λ i j = Λ⁻¹ * Q i j := by simp [uniformizedChain_apply, hij]

/-- Recovery of the generator from the uniformized chain: `Λ • (P_Λ - I) = Q` when `Λ ≠ 0`. -/
theorem smul_uniformizedChain_sub_one (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Λ • (uniformizedChain Q Λ - 1) = Q := by
  rw [uniformizedChain_def, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hΛ, one_smul]

/-- For any `Λ ≠ 0`, detailed balance holds for `uniformizedChain Q Λ` iff it holds for `Q`. -/
theorem detailedBalance_uniformizedChain_iff (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (π : S → ℝ) :
    (∀ x y, π x * uniformizedChain Q Λ x y = π y * uniformizedChain Q Λ y x) ↔
      (∀ x y, π x * Q x y = π y * Q y x) := by
  refine forall₂_congr fun x y ↦ ?_; by_cases hxy : x = y
  · subst hxy; simp
  · rw [uniformizedChain_of_ne Q Λ hxy, uniformizedChain_of_ne Q Λ (Ne.symm hxy)]
    exact ⟨fun h ↦ mul_left_cancel₀ (inv_ne_zero hΛ) (by linear_combination h),
      fun h ↦ by linear_combination Λ⁻¹ * h⟩

variable [Fintype S]

/-- Every row of `uniformizedChain Q Λ` sums to `1` when row `i` of `Q` sums to `0`. -/
theorem sum_uniformizedChain_row {Q : Matrix S S ℝ} (Λ : ℝ) {i : S} (hrow : ∑ j, Q i j = 0) :
    ∑ j, uniformizedChain Q Λ i j = 1 := by
  simp only [uniformizedChain_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero,
    add_zero]
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ Matrix.one_apply_ne hji.symm) (by simp)]
  exact Matrix.one_apply_eq i

/-- For any `Q` with zero row sums, `uniformizedChain Q Λ = uniformizedMatrix Q Λ`. -/
theorem uniformizedChain_eq_uniformizedMatrix {Q : Matrix S S ℝ}
    (hrow : ∀ i, ∑ j, Q i j = 0) (Λ : ℝ) :
    uniformizedChain Q Λ = ProbabilityTheory.uniformizedMatrix Q Λ := by
  let q : S → S → ℝ := Q
  ext i j; change uniformizedChain Q Λ i j = ProbabilityTheory.uniformizedMatrix q Λ i j
  by_cases hij : i = j
  · subst hij; rw [uniformizedChain_diag, ProbabilityTheory.uniformizedMatrix_diag q Λ i]
    have hd : ProbabilityTheory.outgoingRate q i = -Q i i := by
      rw [← departureRate_eq_outgoingRate Q i]; exact departureRate_eq_neg_diag_of_row_sum (hrow i)
    rw [hd]; ring
  · rw [uniformizedChain_of_ne Q Λ hij, ProbabilityTheory.uniformizedMatrix_of_ne q Λ hij]; ring

/-- For a Markov generator `Q`, `uniformizedChain Q Λ` coincides with `uniformizedMatrix Q Λ`. -/
theorem IsMarkovGenerator.uniformizedChain_eq_uniformizedMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (Λ : ℝ) :
    uniformizedChain Q Λ = ProbabilityTheory.uniformizedMatrix Q Λ :=
  Matrix.uniformizedChain_eq_uniformizedMatrix hQ.row_sum Λ

/-- For a Markov generator `Q`, any `Λ > 0` dominating all departure rates makes
`uniformizedChain Q Λ` a row-stochastic matrix. -/
theorem isStochasticMatrix_uniformizedChain {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) :
    ProbabilityTheory.IsStochasticMatrix (uniformizedChain Q Λ) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ sum_uniformizedChain_row Λ (hQ.row_sum i)⟩
  by_cases hij : i = j
  · subst hij; rw [uniformizedChain_diag, hQ.diag_eq_neg_departureRate i]
    linarith [(div_le_one hΛ).mpr (hbound i),
      show Λ⁻¹ * -departureRate Q i = -(departureRate Q i / Λ) by ring]
  · rw [uniformizedChain_of_ne Q Λ hij]; exact mul_nonneg (inv_nonneg.mpr hΛ.le) (hQ.offDiag hij)

/-- Every natural-number power of a stochastic uniformized chain is row-stochastic. -/
theorem isStochasticMatrix_uniformizedChain_pow {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) (n : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (uniformizedChain Q Λ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact ProbabilityTheory.isStochasticMatrix_one
  | succ n ih => rw [pow_succ]; exact ih.mul (isStochasticMatrix_uniformizedChain hQ hΛ hbound)

/-- Under the same uniformization bound, `uniformizedChain Q Λ` is a row-stochastic kernel. -/
theorem isRowStochasticKernel_uniformizedChain {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ i, departureRate Q i ≤ Λ) :
    ProbabilityTheory.IsRowStochasticKernel (uniformizedChain Q Λ) :=
  let P : S → S → ℝ := uniformizedChain Q Λ
  (ProbabilityTheory.isRowStochasticKernel_iff P).mpr
    (isStochasticMatrix_uniformizedChain hQ hΛ hbound)

/-- For any `Λ ≠ 0`, `π` is stationary for `uniformizedChain Q Λ` iff `π ᵥ* Q = 0`. -/
theorem isStationaryMeasure_uniformizedChain_iff (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (π : S → ℝ) : ProbabilityTheory.IsStationaryMeasure (uniformizedChain Q Λ) π ↔ π ᵥ* Q = 0 := by
  rw [ProbabilityTheory.isStationaryMeasure_iff, uniformizedChain_def, vecMul_add, vecMul_one,
    vecMul_smul, add_eq_left]
  exact ⟨fun h ↦ (smul_eq_zero.mp h).resolve_left (inv_ne_zero hΛ), fun h ↦ by rw [h, smul_zero]⟩

end UniformizedChain

/-! ### 3. Exponential semigroup, Poisson uniformization, and contractions -/

section StochasticContractions
variable {S : Type*} [Fintype S]
/-- Every row of a real row-stochastic matrix has `L¹` sum equal to `1`. -/
theorem sum_abs_row_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i : S) : ∑ j, |P i j| = 1 := by
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hP.nonneg i j), hP.row_sum i]

/-- Every real row-stochastic matrix has `L∞` operator norm at most `1`. -/
theorem linfty_opNorm_le_one_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    (open scoped Matrix.Norms.Operator in ‖P‖) ≤ 1 := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖P i j‖₊) ≤ 1 := Finset.sup_le fun i _ ↦ by
    rw [← NNReal.coe_le_coe]; push_cast
    simpa [Real.norm_eq_abs] using (sum_abs_row_of_isStochasticMatrix hP i).le
  exact_mod_cast hnn

/-- On a nonempty finite state space, a real row-stochastic matrix has `L∞` operator norm `1`. -/
theorem linfty_opNorm_eq_one_of_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    (open scoped Matrix.Norms.Operator in ‖P‖) = 1 := by
  open scoped Matrix.Norms.Operator in
  refine le_antisymm (linfty_opNorm_le_one_of_isStochasticMatrix hP) ?_
  obtain ⟨i⟩ := ‹Nonempty S›; rw [Matrix.linfty_opNorm_def]
  have hge : (1 : NNReal) ≤ Finset.univ.sup fun k : S ↦ ∑ j : S, ‖P k j‖₊ :=
    le_trans (by
      rw [← NNReal.coe_le_coe]; push_cast
      simpa [Real.norm_eq_abs] using (sum_abs_row_of_isStochasticMatrix hP i).ge)
      (Finset.le_sup (f := fun k : S ↦ ∑ j : S, ‖P k j‖₊) (Finset.mem_univ i))
  exact_mod_cast hge

/-- `L¹` (total-variation) contraction of left multiplication by a real row-stochastic matrix. -/
theorem sum_abs_vecMul_le_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (v : S → ℝ) :
    ∑ j, |(v ᵥ* P) j| ≤ ∑ i, |v i| := by
  calc ∑ j, |(v ᵥ* P) j| = ∑ j, |∑ i, v i * P i j| := by simp [Matrix.vecMul, dotProduct]
    _ ≤ ∑ j, ∑ i, |v i * P i j| := Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ i, |v i| * P i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg _ _)]
    _ = ∑ i, ∑ j, |v i| * P i j := Finset.sum_comm
    _ = ∑ i, |v i| * ∑ j, P i j := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i, |v i| := by simp [hP.row_sum]

/-- Total-variation contraction for pairs of signed weights under a real row-stochastic matrix. -/
theorem sum_abs_vecMul_sub_le_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (μ ν : S → ℝ) :
    ∑ j, |(μ ᵥ* P) j - (ν ᵥ* P) j| ≤ ∑ i, |μ i - ν i| := by
  simpa [sub_vecMul, Pi.sub_apply] using sum_abs_vecMul_le_of_isStochasticMatrix hP (μ - ν)

/-- `L∞` contraction of right multiplication by a real row-stochastic matrix: `‖P *ᵥ f‖ ≤ ‖f‖`. -/
theorem norm_mulVec_le_of_isStochasticMatrix {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (f : S → ℝ) : ‖P *ᵥ f‖ ≤ ‖f‖ := by
  open scoped Matrix.Norms.Operator in
  exact (Matrix.linfty_opNorm_mulVec P f).trans <| (mul_le_mul_of_nonneg_right
    (linfty_opNorm_le_one_of_isStochasticMatrix hP) (norm_nonneg f)).trans (one_mul _).le

end StochasticContractions

section ExponentialSemigroup
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Semigroup law for the matrix exponential: `exp ((s + t) • Q) = exp (s • Q) * exp (t • Q)`. -/
theorem exp_add_smul (Q : Matrix S S ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • Q) = NormedSpace.exp (s • Q) * NormedSpace.exp (t • Q) := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_add_smul Q s t

/-- The matrix exponential `exp (t • Q)` commutes with `Q`. -/
theorem exp_smul_mul_self (Q : Matrix S S ℝ) (t : ℝ) :
    NormedSpace.exp (t • Q) * Q = Q * NormedSpace.exp (t • Q) := by
  open scoped Matrix.Norms.Operator in
  exact (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q t).unique
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t)

/-- Matrix-valued forward Kolmogorov derivative `d/dt exp (t • Q) = exp (t • Q) * Q`. -/
theorem hasDerivAt_exp_smul (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q)) (NormedSpace.exp (t • Q) * Q) t := by
  open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const (𝕂 := ℝ) Q t

/-- Matrix-valued backward Kolmogorov derivative `d/dt exp (t • Q) = Q * exp (t • Q)`. -/
theorem hasDerivAt_exp_smul_left (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q)) (Q * NormedSpace.exp (t • Q)) t := by
  open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t

/-- Continuity of `t ↦ NormedSpace.exp (t • Q)`. -/
theorem continuous_exp_smul (Q : Matrix S S ℝ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Q)) := by
  open scoped Matrix.Norms.Operator in exact (differentiable_exp_smul_const (𝕂 := ℝ) Q).continuous

private lemma hasSum_exp_series (A : Matrix S S ℝ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

/-- **Exact Poisson uniformization series** for the matrix exponential `exp (t • Q)`: for any
`Λ ≠ 0`, `∑' n, (e^{-Λ t} (Λ t)^n / n!) • P_Λ^n = exp (t • Q)`. -/
theorem hasSum_exp_smul_uniformizedChain (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) • uniformizedChain Q Λ ^ n)
      (NormedSpace.exp (t • Q)) := by
  set P : Matrix S S ℝ := uniformizedChain Q Λ
  have hsplit : t • Q = (-(Λ * t)) • (1 : Matrix S S ℝ) + (Λ * t) • P := by
    ext i j; simp only [P, uniformizedChain_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcancel : Λ * t * (Λ⁻¹ * Q i j) = t * Q i j := by
      calc Λ * t * (Λ⁻¹ * Q i j) = (Λ * Λ⁻¹) * (t * Q i j) := by ring
        _ = t * Q i j := by rw [mul_inv_cancel₀ hΛ, one_mul]
    linear_combination -hcancel
  have hexp : NormedSpace.exp (t • Q) = Real.exp (-(Λ * t)) • NormedSpace.exp ((Λ * t) • P) := by
    rw [hsplit, Matrix.exp_add_of_commute _ _ (((Commute.one_left P).smul_left _).smul_right _),
      Matrix.exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hscaled := (hasSum_exp_series ((Λ * t) • P)).const_smul (Real.exp (-(Λ * t)))
  rw [← hexp] at hscaled
  exact hscaled.congr_fun fun n ↦ by rw [smul_pow, smul_smul, smul_smul]; congr 1; ring

/-- Summability of the Poisson uniformization series for `NormedSpace.exp (t • Q)`. -/
theorem summable_exp_smul_uniformizedChain (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) :
    Summable fun n : ℕ ↦
      (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) • uniformizedChain Q Λ ^ n :=
  (hasSum_exp_smul_uniformizedChain Q hΛ t).summable

/-- `tsum` form of the Poisson uniformization expansion for `NormedSpace.exp (t • Q)`. -/
theorem exp_smul_eq_tsum_uniformizedChain (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • Q) = ∑' n : ℕ,
      (Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ))) • uniformizedChain Q Λ ^ n :=
  (hasSum_exp_smul_uniformizedChain Q hΛ t).tsum_eq.symm

/-- Entrywise Poisson uniformization series for `NormedSpace.exp (t • Q) i j`. -/
theorem hasSum_exp_smul_uniformizedChain_apply (Q : Matrix S S ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (t : ℝ) (i j : S) :
    HasSum (fun n : ℕ ↦
      Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) * (uniformizedChain Q Λ ^ n) i j)
      (NormedSpace.exp (t • Q) i j) :=
  let eval : Matrix S S ℝ →+ ℝ := ⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩
  ((hasSum_exp_smul_uniformizedChain Q hΛ t).map eval (continuous_apply_apply i j)).congr_fun
    fun _ ↦ rfl

/-- **Scaled Poisson uniformization series**: for any `c, τ, Λ : ℝ` with `Λ ≠ 0`,
`∑' n, (e^{-Λ τ} ((Λ τ)^n / n!) c^n) • P_Λ^n = e^{-Λ (1 - c) τ} • exp ((c * τ) • Q)`. -/
theorem hasSum_scaled_uniformizedChain (Q : Matrix S S ℝ) (c τ : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-(Λ * τ)) * ((Λ * τ) ^ n / (n.factorial : ℝ)) * c ^ n) •
        uniformizedChain Q Λ ^ n)
      (Real.exp (-(Λ * (1 - c) * τ)) • NormedSpace.exp ((c * τ) • Q)) := by
  refine ((hasSum_exp_smul_uniformizedChain Q hΛ (c * τ)).const_smul
    (Real.exp (-(Λ * (1 - c) * τ)))).congr_fun fun n ↦ ?_
  rw [smul_smul]; congr 1
  have hexp_mul : Real.exp (-(Λ * (1 - c) * τ)) * Real.exp (-(Λ * (c * τ))) =
      Real.exp (-(Λ * τ)) := by rw [← Real.exp_add]; congr 1; ring
  have hpow : (Λ * (c * τ)) ^ n = (Λ * τ) ^ n * c ^ n := by rw [← mul_pow]; congr 1; ring
  rw [hpow, ← hexp_mul]; ring

/-- Summability of the scaled Poisson uniformization series. -/
theorem summable_scaled_uniformizedChain (Q : Matrix S S ℝ) (c τ : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Summable fun n : ℕ ↦
      (Real.exp (-(Λ * τ)) * ((Λ * τ) ^ n / (n.factorial : ℝ)) * c ^ n) •
        uniformizedChain Q Λ ^ n :=
  (hasSum_scaled_uniformizedChain Q c τ hΛ).summable

/-- `tsum` form of the scaled Poisson uniformization series. -/
theorem scaled_uniformizedChain_tsum_eq (Q : Matrix S S ℝ) (c τ : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∑' n : ℕ, (Real.exp (-(Λ * τ)) * ((Λ * τ) ^ n / (n.factorial : ℝ)) * c ^ n) •
        uniformizedChain Q Λ ^ n =
      Real.exp (-(Λ * (1 - c) * τ)) • NormedSpace.exp ((c * τ) • Q) :=
  (hasSum_scaled_uniformizedChain Q c τ hΛ).tsum_eq

private lemma jumpRateMatrix_pow_mulVec (q : S → S → ℝ) (n : ℕ) (f : S → ℝ) :
    (ProbabilityTheory.jumpRateMatrix q ^ n) *ᵥ f = (ProbabilityTheory.jumpGeneratorCLM q ^ n) f :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, mul_apply_eq_comp,
      ProbabilityTheory.jumpRateMatrix_mulVec, ProbabilityTheory.jumpGeneratorCLM_apply]) n

/-- Bridge between the matrix exponential of `ProbabilityTheory.jumpRateMatrix q` and
`ProbabilityTheory.jumpSemigroup q` acting on observables `f : S → ℝ`. -/
theorem exp_smul_jumpRateMatrix_mulVec (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) :
    NormedSpace.exp (t • ProbabilityTheory.jumpRateMatrix q) *ᵥ f =
      ProbabilityTheory.jumpSemigroup q t f := by
  let M : Matrix S S ℝ := ProbabilityTheory.jumpRateMatrix q
  let mulF : Matrix S S ℝ →+ (S → ℝ) := ⟨⟨fun A ↦ A *ᵥ f, Matrix.zero_mulVec f⟩,
    fun A B ↦ Matrix.add_mulVec A B f⟩
  have hcont : Continuous mulF := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
  have hlhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) • ((M ^ n) *ᵥ f))
      (NormedSpace.exp (t • M) *ᵥ f) := by
    refine ((hasSum_exp_series (t • M)).map mulF hcont).congr_fun fun n ↦ ?_
    change _ = (((n.factorial : ℝ)⁻¹) • ((t • M) ^ n)) *ᵥ f
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
  have hrhs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) • ((M ^ n) *ᵥ f))
      (ProbabilityTheory.jumpSemigroup q t f) := by
    rw [ProbabilityTheory.jumpSemigroup_def]
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (t • ProbabilityTheory.jumpGeneratorCLM q)).mapL
        (ContinuousLinearMap.apply ℝ (S → ℝ) f)).congr_fun fun n ↦ ?_
    change _ = (((n.factorial : ℝ)⁻¹) • ((t • ProbabilityTheory.jumpGeneratorCLM q) ^ n)) f
    rw [smul_pow, smul_apply, smul_apply, smul_smul, ← jumpRateMatrix_pow_mulVec q n f]
  exact hlhs.unique hrhs

/-- For any real matrix `Q` with zero row sums, `NormedSpace.exp (t • Q) *ᵥ f` agrees with
`ProbabilityTheory.jumpSemigroup Q t f`. -/
theorem exp_smul_mulVec_eq_jumpSemigroup {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ j, Q i j = 0)
    (t : ℝ) (f : S → ℝ) :
    NormedSpace.exp (t • Q) *ᵥ f = ProbabilityTheory.jumpSemigroup Q t f := by
  simpa [jumpRateMatrix_eq_self_of_row_sum hrow] using exp_smul_jumpRateMatrix_mulVec Q t f

/-- For a Markov generator `Q`, `NormedSpace.exp (t • Q) *ᵥ f` agrees with
`ProbabilityTheory.jumpSemigroup Q t f`. -/
theorem IsMarkovGenerator.exp_smul_mulVec_eq_jumpSemigroup {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (t : ℝ) (f : S → ℝ) :
    NormedSpace.exp (t • Q) *ᵥ f = ProbabilityTheory.jumpSemigroup Q t f :=
  Matrix.exp_smul_mulVec_eq_jumpSemigroup hQ.row_sum t f

/-- If every row of `Q` sums to `0`, every row of `NormedSpace.exp (t • Q)` sums to `1`. -/
theorem sum_exp_smul_row_eq_one {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ j, Q i j = 0)
    (t : ℝ) (i : S) : ∑ j, NormedSpace.exp (t • Q) i j = 1 := by
  have h := congr_fun (exp_smul_mulVec_eq_jumpSemigroup hrow t (fun _ ↦ (1 : ℝ))) i
  have hc := congr_fun (ProbabilityTheory.jumpSemigroup_const (q := (Q : S → S → ℝ)) t 1) i
  simpa [Matrix.mulVec, dotProduct] using h.trans hc

/-- For a Markov generator `Q` and `0 ≤ t`, `NormedSpace.exp (t • Q)` is row-stochastic. -/
theorem isStochasticMatrix_exp_smul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) : ProbabilityTheory.IsStochasticMatrix (NormedSpace.exp (t • Q)) :=
  ProbabilityTheory.isStochasticMatrix_iff _ |>.mpr
    ⟨(Matrix.isMetzler_iff_forall_exp_nonneg Q).mp hQ.isMetzler t ht,
      sum_exp_smul_row_eq_one hQ.row_sum t⟩

/-- For a Markov generator `Q`, `t : ℝ≥0 ↦ exp ((t : ℝ) • Q)` is a matrix transition semigroup. -/
theorem IsMarkovGenerator.isMatrixTransitionSemigroup_exp_smul {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    ProbabilityTheory.IsMatrixTransitionSemigroup
      (fun t : NNReal ↦ NormedSpace.exp ((t : ℝ) • Q)) := by
  rw [ProbabilityTheory.isMatrixTransitionSemigroup_iff]
  exact ⟨by simp, fun s t ↦ by simpa [NNReal.coe_add] using exp_add_smul Q (s : ℝ) (t : ℝ),
    fun t ↦ isStochasticMatrix_exp_smul hQ t.coe_nonneg⟩

/-- Every row of `NormedSpace.exp (t • Q)` (`0 ≤ t`) has `L¹` sum equal to `1`. -/
theorem sum_abs_exp_smul_row {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    (i : S) : ∑ j, |NormedSpace.exp (t • Q) i j| = 1 :=
  sum_abs_row_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht) i

/-- For a Markov generator `Q` and `0 ≤ t`, `‖NormedSpace.exp (t • Q)‖ ≤ 1` in `L∞` op-norm. -/
theorem linfty_opNorm_exp_smul_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) : (open scoped Matrix.Norms.Operator in ‖NormedSpace.exp (t • Q)‖) ≤ 1 :=
  linfty_opNorm_le_one_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht)

/-- On a nonempty finite state space, `‖NormedSpace.exp (t • Q)‖ = 1` (`0 ≤ t`). -/
theorem linfty_opNorm_exp_smul_eq_one [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {t : ℝ} (ht : 0 ≤ t) : (open scoped Matrix.Norms.Operator in ‖NormedSpace.exp (t • Q)‖) = 1 :=
  linfty_opNorm_eq_one_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht)

/-- `L¹` contraction of left multiplication by `NormedSpace.exp (t • Q)` (`0 ≤ t`). -/
theorem sum_abs_vecMul_exp_smul_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) (v : S → ℝ) : ∑ j, |(v ᵥ* NormedSpace.exp (t • Q)) j| ≤ ∑ i, |v i| :=
  sum_abs_vecMul_le_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht) v

/-- Total-variation contraction of the CTMC semigroup `NormedSpace.exp (t • Q)` (`0 ≤ t`). -/
theorem sum_abs_vecMul_exp_smul_sub_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) (μ ν : S → ℝ) :
    ∑ j, |(μ ᵥ* NormedSpace.exp (t • Q)) j - (ν ᵥ* NormedSpace.exp (t • Q)) j| ≤
      ∑ i, |μ i - ν i| :=
  sum_abs_vecMul_sub_le_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht) μ ν

/-- `L∞` contraction of right multiplication by `NormedSpace.exp (t • Q)` (`0 ≤ t`). -/
theorem norm_exp_smul_mulVec_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    (f : S → ℝ) : ‖NormedSpace.exp (t • Q) *ᵥ f‖ ≤ ‖f‖ :=
  norm_mulVec_le_of_isStochasticMatrix (isStochasticMatrix_exp_smul hQ ht) f

end ExponentialSemigroup

/-! ### 4. Entrywise matrix interval integrals -/

section MatrixIntervalIntegral
section General
variable {m n : Type*}

/-- Entrywise interval integral of `A : ℝ → Matrix m n ℝ` over `[a, b]`. -/
noncomputable def matrixIntervalIntegral (A : ℝ → Matrix m n ℝ) (a b : ℝ) : Matrix m n ℝ :=
  fun i j ↦ ∫ x in a..b, A x i j

/-- Definitional expansion of `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_def (A : ℝ → Matrix m n ℝ) (a b : ℝ) :
    matrixIntervalIntegral A a b = fun i j ↦ ∫ x in a..b, A x i j := rfl

/-- Entrywise evaluation of `Matrix.matrixIntervalIntegral`. -/
@[simp, grind =] theorem matrixIntervalIntegral_apply (A : ℝ → Matrix m n ℝ) (a b : ℝ) (i : m)
    (j : n) : matrixIntervalIntegral A a b i j = ∫ x in a..b, A x i j := rfl

/-- The matrix interval integral over `[a, a]` vanishes. -/
@[simp] theorem matrixIntervalIntegral_same (A : ℝ → Matrix m n ℝ) (a : ℝ) :
    matrixIntervalIntegral A a a = 0 := by ext i j; simp [matrixIntervalIntegral_apply]

/-- Reversing the integration bounds negates `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_symm (A : ℝ → Matrix m n ℝ) (a b : ℝ) :
    matrixIntervalIntegral A b a = -matrixIntervalIntegral A a b :=
  Matrix.ext fun _ _ ↦ intervalIntegral.integral_symm a b

/-- The matrix interval integral of the zero function is zero. -/
@[simp] theorem matrixIntervalIntegral_zero (a b : ℝ) :
    matrixIntervalIntegral (fun _ ↦ (0 : Matrix m n ℝ)) a b = 0 := by
  ext i j; simp [matrixIntervalIntegral_apply]

/-- The matrix interval integral of a constant matrix `C` over `[a, b]` is `(b - a) • C`. -/
theorem matrixIntervalIntegral_const (C : Matrix m n ℝ) (a b : ℝ) :
    matrixIntervalIntegral (fun _ ↦ C) a b = (b - a) • C := by
  ext i j; simp [matrixIntervalIntegral_apply, smul_eq_mul]

/-- Negation commutes with `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_neg (A : ℝ → Matrix m n ℝ) (a b : ℝ) :
    matrixIntervalIntegral (fun x ↦ -A x) a b = -matrixIntervalIntegral A a b :=
  Matrix.ext fun _ _ ↦ intervalIntegral.integral_neg

/-- Scalar multiplication commutes with `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_smul (c : ℝ) (A : ℝ → Matrix m n ℝ) (a b : ℝ) :
    matrixIntervalIntegral (fun x ↦ c • A x) a b = c • matrixIntervalIntegral A a b := by
  ext i j; simp [matrixIntervalIntegral_apply, intervalIntegral.integral_const_mul]

/-- Additivity of `Matrix.matrixIntervalIntegral` for entrywise interval-integrable functions. -/
theorem matrixIntervalIntegral_add {A B : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hA : ∀ i j, IntervalIntegrable (fun x ↦ A x i j) volume a b)
    (hB : ∀ i j, IntervalIntegrable (fun x ↦ B x i j) volume a b) :
    matrixIntervalIntegral (fun x ↦ A x + B x) a b =
      matrixIntervalIntegral A a b + matrixIntervalIntegral B a b :=
  Matrix.ext fun i j ↦ intervalIntegral.integral_add (hA i j) (hB i j)

/-- Subtraction linearity of `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_sub {A B : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hA : ∀ i j, IntervalIntegrable (fun x ↦ A x i j) volume a b)
    (hB : ∀ i j, IntervalIntegrable (fun x ↦ B x i j) volume a b) :
    matrixIntervalIntegral (fun x ↦ A x - B x) a b =
      matrixIntervalIntegral A a b - matrixIntervalIntegral B a b :=
  Matrix.ext fun i j ↦ intervalIntegral.integral_sub (hA i j) (hB i j)

/-- Interval splitting: `∫ a..b + ∫ b..c = ∫ a..c` for `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_add_adjacent_intervals {A : ℝ → Matrix m n ℝ} {a b c : ℝ}
    (hab : ∀ i j, IntervalIntegrable (fun x ↦ A x i j) volume a b)
    (hbc : ∀ i j, IntervalIntegrable (fun x ↦ A x i j) volume b c) :
    matrixIntervalIntegral A a b + matrixIntervalIntegral A b c =
      matrixIntervalIntegral A a c :=
  Matrix.ext fun i j ↦ intervalIntegral.integral_add_adjacent_intervals (hab i j) (hbc i j)

/-- FTC for `Matrix.matrixIntervalIntegral` under entrywise integrability of `F'`. -/
theorem matrixIntervalIntegral_deriv_eq_sub {F F' : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x)
    (hint : ∀ i j, IntervalIntegrable (fun x ↦ F' x i j) volume a b) :
    matrixIntervalIntegral F' a b = F b - F a := by
  ext i j
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ F t i j) (F' x i j) x := fun x hx ↦
    HasFDerivAtFilter.of_isLittleOTVS (((hderiv x hx).isLittleOTVS.proj i).proj j)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint i j)

/-- FTC for `Matrix.matrixIntervalIntegral` with `F'` continuous on `Set.uIcc a b`. -/
theorem matrixIntervalIntegral_deriv_eq_sub_of_continuousOn {F F' : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x)
    (hcont : ContinuousOn F' (Set.uIcc a b)) : matrixIntervalIntegral F' a b = F b - F a :=
  matrixIntervalIntegral_deriv_eq_sub hderiv fun i j ↦
    ((continuous_apply_apply i j).comp_continuousOn hcont).intervalIntegrable

/-- Entrywise continuity on `Set.uIcc a b` implies entrywise interval integrability. -/
theorem intervalIntegrable_apply_of_continuousOn {A : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hcont : ContinuousOn A (Set.uIcc a b)) (i : m) (j : n) :
    IntervalIntegrable (fun x ↦ A x i j) volume a b :=
  ((continuous_apply_apply i j).comp_continuousOn hcont).intervalIntegrable

/-- Global continuity of a matrix-valued curve implies entrywise interval integrability. -/
theorem intervalIntegrable_apply_of_continuous {A : ℝ → Matrix m n ℝ} (hcont : Continuous A)
    (a b : ℝ) (i : m) (j : n) : IntervalIntegrable (fun x ↦ A x i j) volume a b :=
  ((continuous_apply_apply i j).comp hcont).intervalIntegrable a b

/-- Entrywise nonnegativity on `[a, b]` (`a ≤ b`) is preserved by `matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_apply_nonneg {A : ℝ → Matrix m n ℝ} {a b : ℝ} (hab : a ≤ b)
    {i : m} {j : n} (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ A x i j) :
    0 ≤ matrixIntervalIntegral A a b i j := intervalIntegral.integral_nonneg hab hnonneg

/-- Entrywise nonnegativity of `Matrix.matrixIntervalIntegral A a b` (`a ≤ b`). -/
theorem isEntrywiseNonneg_matrixIntervalIntegral {A : ℝ → Matrix m n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Icc a b, (A x).IsEntrywiseNonneg) :
    (matrixIntervalIntegral A a b).IsEntrywiseNonneg :=
  fun i j ↦ matrixIntervalIntegral_apply_nonneg hab fun x hx ↦ (hnonneg x hx).apply i j

/-- Entrywise absolute-value inequality `|∫ a..b, A x i j| ≤ ∫ a..b, |A x i j|` for `a ≤ b`. -/
theorem abs_matrixIntervalIntegral_apply_le {A : ℝ → Matrix m n ℝ} {a b : ℝ} (hab : a ≤ b)
    (i : m) (j : n) : |matrixIntervalIntegral A a b i j| ≤ ∫ x in a..b, |A x i j| := by
  simpa [matrixIntervalIntegral_apply, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm hab (f := fun x ↦ A x i j)

end General
section FiniteMulAndNorms
variable {m n p : Type*}

/-- Right multiplication by a constant matrix commutes with `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_mul_const [Fintype n] {A : ℝ → Matrix m n ℝ} (B : Matrix n p ℝ)
    {a b : ℝ} (hA : ∀ i k, IntervalIntegrable (fun x ↦ A x i k) volume a b) :
    matrixIntervalIntegral (fun x ↦ A x * B) a b = matrixIntervalIntegral A a b * B := by
  ext i j; simp only [matrixIntervalIntegral_apply, Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hA i k).mul_const (B k j)]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_mul_const (B k j) _

/-- Left multiplication by a constant matrix commutes with `Matrix.matrixIntervalIntegral`. -/
theorem matrixIntervalIntegral_const_mul [Fintype n] (C : Matrix m n ℝ) {A : ℝ → Matrix n p ℝ}
    {a b : ℝ} (hA : ∀ k j, IntervalIntegrable (fun x ↦ A x k j) volume a b) :
    matrixIntervalIntegral (fun x ↦ C * A x) a b = C * matrixIntervalIntegral A a b := by
  ext i j; simp only [matrixIntervalIntegral_apply, Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hA k j).const_mul (C i k)]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul (C i k) _

/-- Interval integrability of each entry of a product of two continuous matrix curves. -/
theorem intervalIntegrable_matrix_mul_apply [Fintype n] {A : ℝ → Matrix m n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : Continuous A) (hB : Continuous B) (a b : ℝ) (i : m) (j : p) :
    IntervalIntegrable (fun x ↦ (A x * B x) i j) volume a b :=
  intervalIntegrable_apply_of_continuous (hA.matrix_mul hB) a b i j

/-- Row sum commutes with `Matrix.matrixIntervalIntegral`. -/
theorem sum_matrixIntervalIntegral_row [Fintype n] {A : ℝ → Matrix m n ℝ} {a b : ℝ} (i : m)
    (hA : ∀ j, IntervalIntegrable (fun x ↦ A x i j) volume a b) :
    ∑ j, matrixIntervalIntegral A a b i j = ∫ x in a..b, ∑ j, A x i j := by
  simpa [matrixIntervalIntegral_apply] using
    (intervalIntegral.integral_finsetSum fun _ _ ↦ hA _).symm

/-- Row-sum absolute inequality for `Matrix.matrixIntervalIntegral` when `a ≤ b`. -/
theorem sum_abs_matrixIntervalIntegral_row_le [Fintype n] {A : ℝ → Matrix m n ℝ} {a b : ℝ}
    (hab : a ≤ b) (i : m) (hA : ∀ j, IntervalIntegrable (fun x ↦ A x i j) volume a b) :
    ∑ j, |matrixIntervalIntegral A a b i j| ≤ ∫ x in a..b, ∑ j, |A x i j| :=
  (Finset.sum_le_sum fun j _ ↦ abs_matrixIntervalIntegral_apply_le hab i j).trans
    (intervalIntegral.integral_finsetSum fun j _ ↦ (hA j).abs).symm.le

open scoped Matrix.Norms.Operator in
/-- Triangle inequality in the `L∞` operator norm for `Matrix.matrixIntervalIntegral` (`a ≤ b`). -/
theorem linfty_opNorm_matrixIntervalIntegral_le [Fintype m] [Fintype n] {A : ℝ → Matrix m n ℝ}
    {a b : ℝ} (hab : a ≤ b) (hA : ∀ i j, IntervalIntegrable (fun x ↦ A x i j) volume a b)
    (hnorm : IntervalIntegrable (fun x ↦ ‖A x‖) volume a b) :
    ‖matrixIntervalIntegral A a b‖ ≤ ∫ x in a..b, ‖A x‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hint_nonneg : 0 ≤ ∫ x in a..b, ‖A x‖ :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ norm_nonneg (A x)
  have hrow_le (i : m) : ∑ j : n, |matrixIntervalIntegral A a b i j| ≤ ∫ x in a..b, ‖A x‖ := by
    refine (sum_abs_matrixIntervalIntegral_row_le hab i (hA i)).trans ?_
    have hfun : (fun x ↦ ∑ j : n, |A x i j|) = ∑ j : n, fun x ↦ |A x i j| := by ext x; simp
    refine intervalIntegral.integral_mono_on hab
      (by rw [hfun]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hA i j).abs) hnorm
      fun x _ ↦ ?_
    rw [Matrix.linfty_opNorm_def]
    have hrow : (∑ j : n, ‖A x i j‖₊ : ℝ) ≤
        ((Finset.univ.sup fun k : m ↦ ∑ j : n, ‖A x k j‖₊ : NNReal) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun k : m ↦ ∑ j : n, ‖A x k j‖₊) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using hrow
  have hnn : (Finset.univ.sup fun i : m ↦ ∑ j : n, ‖matrixIntervalIntegral A a b i j‖₊) ≤
      Real.toNNReal (∫ x in a..b, ‖A x‖) := Finset.sup_le fun i _ ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hint_nonneg]; push_cast
    simpa [Real.norm_eq_abs] using hrow_le i
  exact (show ((Finset.univ.sup fun i : m ↦ ∑ j : n,
      ‖matrixIntervalIntegral A a b i j‖₊ : NNReal) : ℝ) ≤
      (Real.toNNReal (∫ x in a..b, ‖A x‖) : ℝ) by exact_mod_cast hnn).trans
    (Real.coe_toNNReal _ hint_nonneg).le

open scoped Matrix.Norms.Operator in
/-- `L∞` operator-norm triangle inequality for `matrixIntervalIntegral` of continuous `A`. -/
theorem linfty_opNorm_matrixIntervalIntegral_le_of_continuousOn [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn A (Set.uIcc a b)) :
    ‖matrixIntervalIntegral A a b‖ ≤ ∫ x in a..b, ‖A x‖ :=
  linfty_opNorm_matrixIntervalIntegral_le hab
    (fun i j ↦ intervalIntegrable_apply_of_continuousOn hcont i j) hcont.norm.intervalIntegrable

/-- Fundamental theorem of calculus applied to `s ↦ NormedSpace.exp (s • Q)`. -/
theorem exp_smul_sub_eq_matrixIntervalIntegral {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (a b : ℝ) :
    NormedSpace.exp (b • Q) - NormedSpace.exp (a • Q) =
      matrixIntervalIntegral (fun s ↦ NormedSpace.exp (s • Q) * Q) a b :=
  (matrixIntervalIntegral_deriv_eq_sub_of_continuousOn (fun s _ ↦ hasDerivAt_exp_smul Q s)
    ((continuous_exp_smul Q).matrix_mul continuous_const).continuousOn).symm

end FiniteMulAndNorms

end MatrixIntervalIntegral

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric two-state flip generator `Q_flip` of rate `1` on `Fin 2`: diagonal `-1`,
off-diagonal `1`. -/
def flipGeneratorFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 1

/-- Definitional expansion of `Matrix.flipGeneratorFinTwo`. -/
theorem flipGeneratorFinTwo_def :
    flipGeneratorFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 1 := rfl

/-- Entrywise evaluation of `Matrix.flipGeneratorFinTwo`. -/
@[simp, grind =] theorem flipGeneratorFinTwo_apply (i j : Fin 2) :
    flipGeneratorFinTwo i j = if i = j then (-1 : ℝ) else 1 := rfl

/-- Positive witness: `Matrix.flipGeneratorFinTwo` is a Markov generator on `Fin 2`. -/
theorem isMarkovGenerator_flipGeneratorFinTwo : flipGeneratorFinTwo.IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ by simp [flipGeneratorFinTwo_apply, hij], fun i ↦ ?_⟩
  fin_cases i <;> norm_num [flipGeneratorFinTwo_apply, Fin.sum_univ_two]

/-- `Matrix.flipGeneratorFinTwo` is nonzero. -/
theorem flipGeneratorFinTwo_ne_zero : flipGeneratorFinTwo ≠ 0 := fun h ↦ by
  have h01 := congr_fun (congr_fun h 0) 1; norm_num [flipGeneratorFinTwo_apply] at h01

/-- Every state of `Matrix.flipGeneratorFinTwo` has departure rate `1`. -/
theorem departureRate_flipGeneratorFinTwo (i : Fin 2) :
    departureRate flipGeneratorFinTwo i = 1 := by
  rw [isMarkovGenerator_flipGeneratorFinTwo.departureRate_eq_neg_diag i, flipGeneratorFinTwo_apply]
  norm_num

/-- The maximum departure rate of `Matrix.flipGeneratorFinTwo` equals `1`. -/
theorem maxDepartureRate_flipGeneratorFinTwo : maxDepartureRate flipGeneratorFinTwo = 1 :=
  le_antisymm ((maxDepartureRate_le_iff _ _).mpr fun i ↦ (departureRate_flipGeneratorFinTwo i).le)
    (by simpa [departureRate_flipGeneratorFinTwo 0] using
      departureRate_le_maxDepartureRate flipGeneratorFinTwo 0)

/-- Uniformizing `flipGeneratorFinTwo` at `Λ = 1` gives `ProbabilityTheory.swapMatrixFinTwo`. -/
theorem uniformizedChain_flipGeneratorFinTwo_one :
    uniformizedChain flipGeneratorFinTwo 1 = ProbabilityTheory.swapMatrixFinTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [uniformizedChain_apply,
    flipGeneratorFinTwo_apply, ProbabilityTheory.swapMatrixFinTwo_apply]

/-- Non-vacuity witness: there exists a nonzero Markov generator on `Fin 2`. -/
theorem exists_isMarkovGenerator_ne_zero_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q ≠ 0 ∧ Q.IsMarkovGenerator :=
  ⟨flipGeneratorFinTwo, flipGeneratorFinTwo_ne_zero, isMarkovGenerator_flipGeneratorFinTwo⟩

/-- Sharpness witness (row-sum failure): `(1 : Matrix (Fin 2) (Fin 2) ℝ)` is Metzler, yet fails
`Matrix.IsMarkovGenerator` because its rows sum to `1 ≠ 0`. -/
theorem not_isMarkovGenerator_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMetzler ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsMarkovGenerator :=
  ⟨isMetzler_one, fun h ↦ by have hrow := h.row_sum 0; norm_num [Fin.sum_univ_two] at hrow⟩

/-- Sharpness witness (Metzler failure): `-Matrix.flipGeneratorFinTwo` has zero row sums, yet
fails `Matrix.IsMarkovGenerator` because its off-diagonal entries are `-1 < 0`. -/
theorem not_isMarkovGenerator_neg_flipGeneratorFinTwo :
    (∀ i : Fin 2, ∑ j : Fin 2, (-flipGeneratorFinTwo) i j = 0) ∧
      ¬ (-flipGeneratorFinTwo).IsMarkovGenerator :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [flipGeneratorFinTwo_apply, Fin.sum_univ_two], fun h ↦ by
    have hoff := h.offDiag (show (0 : Fin 2) ≠ 1 by decide)
    norm_num [flipGeneratorFinTwo_apply] at hoff⟩

/-- Non-tautology witness: there exists a matrix on `Fin 2` that is not a Markov generator. -/
theorem exists_not_isMarkovGenerator_fin_two :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, ¬ Q.IsMarkovGenerator :=
  ⟨1, not_isMarkovGenerator_one_fin_two.2⟩

end Witnesses

end Matrix
