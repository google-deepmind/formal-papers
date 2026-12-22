module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import TauCeti.Analysis.Matrix.Normed

/-!
# Strong Lumpability, Quotient Aggregations, and Product Generators of Finite Markov Chains

This module develops the finite-state theory of generalized transition rate kernels (CTMCs with
self-transitions), Kemeny--Snell strong lumpability and quotient aggregations for discrete-time
stochastic matrices and continuous-time Markov generators, and independent product (Kronecker-sum)
Markov generators with their product stationary distributions and factorized exponential semigroups,
bridged to `Matrix.IsMarkovGenerator`, `Matrix.uniformizedChain`,
`ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsStationaryMeasure`,
`ProbabilityTheory.IsCTMCGlobalBalance`, `ProbabilityTheory.IsDTMCStationary`, and
`ProbabilityTheory.detKernel`.

## Main declarations

* `ProbabilityTheory.negOutRate`, `ProbabilityTheory.qNeg`, `ProbabilityTheory.stdRateMatrix`,
  `ProbabilityTheory.isMarkovGenerator_stdRateMatrix_iff`,
  `ProbabilityTheory.isMarkovGenerator_stdRateMatrix`, `ProbabilityTheory.stdRateMatrix_eq_iff`,
  `ProbabilityTheory.posRateKernel`, `ProbabilityTheory.stdRateMatrix_posRateKernel`,
  `ProbabilityTheory.exists_posRateKernel_stdRateMatrix`,
  `ProbabilityTheory.departureRate_stdRateMatrix`,
  `ProbabilityTheory.stdRateMatrix_eq_jumpRateMatrix`.
* `ProbabilityTheory.IsStronglyLumpable`, `ProbabilityTheory.lumpedMatrix`,
  `ProbabilityTheory.lumpedMatrix_apply_eq`,
  `ProbabilityTheory.mul_detKernel_eq_detKernel_mul_lumpedMatrix`,
  `ProbabilityTheory.isStronglyLumpable_iff_exists_intertwine`,
  `ProbabilityTheory.isStochasticMatrix_lumpedMatrix`,
  `ProbabilityTheory.isMarkovGenerator_lumpedMatrix`,
  `ProbabilityTheory.pow_mul_detKernel`, `ProbabilityTheory.lumpedMatrix_one_add_smul`,
  `ProbabilityTheory.isStronglyLumpable_one_add_smul_iff`,
  `ProbabilityTheory.lumpedMatrix_uniformizedChain`,
  `ProbabilityTheory.exp_smul_mul_detKernel`, `ProbabilityTheory.lumpedPosRate`,
  `ProbabilityTheory.isStronglyLumpable_stdRateMatrix`,
  `ProbabilityTheory.lumpedMatrix_stdRateMatrix`.
* `ProbabilityTheory.lumpedDist`, `ProbabilityTheory.lumpedDist_eq_vecMul_detKernel`,
  `ProbabilityTheory.isProbWeight_lumpedDist`, `ProbabilityTheory.isStationaryMeasure_lumpedDist`,
  `ProbabilityTheory.isDTMCStationary_lumpedDist`, `ProbabilityTheory.vecMul_lumpedMatrix_eq_zero`,
  `ProbabilityTheory.isCTMCGlobalBalance_iff_vecMul_eq_zero`,
  `ProbabilityTheory.isCTMCGlobalBalance_lumpedDist`,
  `ProbabilityTheory.sum_mul_eq_sum_lumpedDist_mul`,
  `ProbabilityTheory.stationaryAverageCost_lumpedDist`.
* `ProbabilityTheory.liftGenerator`, `ProbabilityTheory.productGenerator`,
  `ProbabilityTheory.liftGenerator_mul_liftGenerator_comm`,
  `ProbabilityTheory.liftGenerator_mul_same`, `ProbabilityTheory.isMarkovGenerator_liftGenerator`,
  `ProbabilityTheory.isMarkovGenerator_productGenerator`,
  `ProbabilityTheory.productGenerator_apply_update_ne`,
  `ProbabilityTheory.productGenerator_apply_diag`,
  `ProbabilityTheory.productGenerator_apply_of_two_ne`,
  `ProbabilityTheory.productDist`, `ProbabilityTheory.isProbWeight_productDist`,
  `ProbabilityTheory.sum_productDist_coord`,
  `ProbabilityTheory.productDist_vecMul_productGenerator_eq_zero`,
  `ProbabilityTheory.exp_liftGenerator`, `ProbabilityTheory.exp_productGenerator`,
  `ProbabilityTheory.exp_smul_productGenerator`,
  `ProbabilityTheory.isStronglyLumpable_productGenerator_eval`.
* `ProbabilityTheory.stdRateMatrix_const_one_fin_two`,
  `ProbabilityTheory.exists_isStronglyLumpable_markovGenerator_fin_three`,
  `ProbabilityTheory.exists_not_isStronglyLumpable_markovGenerator_fin_three`.

## References

* Marie Siew, Kun Guo, Desmond Cai, Lingxiang Li, Tony Q. S. Quek, *Let's Share VMs: Optimal
  Placement and Pricing across Base Stations in MEC Systems*, arXiv:2101.06129 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### 1. Generalized transition rate kernels (self-transitions) -/

section PosRateKernelBasic
variable {S : Type*} [DecidableEq S]

/-- Generalized transition rate kernel agreeing with `Q` off-diagonal and `d` on the diagonal. -/
def posRateKernel (Q : Matrix S S ℝ) (d : S → ℝ) (s t : S) : ℝ := if s = t then d s else Q s t

theorem posRateKernel_def (Q : Matrix S S ℝ) (d : S → ℝ) (s t : S) :
    posRateKernel Q d s t = if s = t then d s else Q s t := rfl

@[simp, grind =] theorem posRateKernel_diag (Q : Matrix S S ℝ) (d : S → ℝ) (s : S) :
    posRateKernel Q d s s = d s := by simp [posRateKernel_def]

@[simp, grind =] theorem posRateKernel_of_ne (Q : Matrix S S ℝ) (d : S → ℝ) {s t : S}
    (hst : s ≠ t) : posRateKernel Q d s t = Q s t := by simp [posRateKernel_def, hst]

end PosRateKernelBasic

section GeneralizedRateKernels
variable {S : Type*} [Fintype S]

/-- Negative total rate `- ∑ t, qPos s t` out of state `s` for a generalized rate kernel `qPos`. -/
def negOutRate (qPos : S → S → ℝ) (s : S) : ℝ := -∑ t : S, qPos s t

theorem negOutRate_def (qPos : S → S → ℝ) (s : S) : negOutRate qPos s = -∑ t : S, qPos s t := rfl

@[simp, grind =] theorem negOutRate_zero (s : S) : negOutRate (0 : S → S → ℝ) s = 0 := by
  simp [negOutRate_def]

/-- `negOutRate` is nonpositive whenever `qPos` is entrywise nonnegative. -/
theorem negOutRate_nonpos {qPos : S → S → ℝ} (hq : ∀ s t, 0 ≤ qPos s t) (s : S) :
    negOutRate qPos s ≤ 0 := neg_nonpos.mpr (Finset.sum_nonneg fun t _ ↦ hq s t)

/-- Additivity of `ProbabilityTheory.negOutRate`. -/
theorem negOutRate_add (q₁ q₂ : S → S → ℝ) (s : S) :
    negOutRate (fun u t ↦ q₁ u t + q₂ u t) s = negOutRate q₁ s + negOutRate q₂ s := by
  simp only [negOutRate_def, Finset.sum_add_distrib, neg_add]

/-- Scalar homogeneity of `ProbabilityTheory.negOutRate`. -/
theorem negOutRate_smul (c : ℝ) (qPos : S → S → ℝ) (s : S) :
    negOutRate (fun u t ↦ c * qPos u t) s = c * negOutRate qPos s := by
  simp only [negOutRate_def, ← Finset.mul_sum, mul_neg]

variable [DecidableEq S]

/-- Diagonal compensating rate matrix `if s = t then negOutRate qPos s else 0`. -/
def qNeg (qPos : S → S → ℝ) (s t : S) : ℝ := if s = t then negOutRate qPos s else 0

theorem qNeg_def (qPos : S → S → ℝ) (s t : S) :
    qNeg qPos s t = if s = t then negOutRate qPos s else 0 := rfl

@[simp, grind =] theorem qNeg_diag (qPos : S → S → ℝ) (s : S) :
    qNeg qPos s s = negOutRate qPos s := by simp [qNeg_def]

@[simp, grind =] theorem qNeg_of_ne (qPos : S → S → ℝ) {s t : S} (hst : s ≠ t) :
    qNeg qPos s t = 0 := by simp [qNeg_def, hst]

/-- Each row of `qNeg qPos` sums to `negOutRate qPos s`. -/
theorem sum_qNeg_row (qPos : S → S → ℝ) (s : S) : ∑ t : S, qNeg qPos s t = negOutRate qPos s := by
  rw [Finset.sum_eq_single s (fun _ _ hts ↦ qNeg_of_ne qPos hts.symm) (by simp), qNeg_diag]

/-- Standard conservative Markov rate matrix `Q = qPos + qNeg qPos`. -/
def stdRateMatrix (qPos : S → S → ℝ) : Matrix S S ℝ := fun s t ↦ qPos s t + qNeg qPos s t

theorem stdRateMatrix_def (qPos : S → S → ℝ) :
    stdRateMatrix qPos = fun s t ↦ qPos s t + qNeg qPos s t := rfl

theorem stdRateMatrix_apply (qPos : S → S → ℝ) (s t : S) :
    stdRateMatrix qPos s t = qPos s t + qNeg qPos s t := rfl

@[simp, grind =] theorem stdRateMatrix_of_ne (qPos : S → S → ℝ) {s t : S} (hst : s ≠ t) :
    stdRateMatrix qPos s t = qPos s t := by simp [stdRateMatrix_apply, hst]

@[simp, grind =] theorem stdRateMatrix_diag (qPos : S → S → ℝ) (s : S) :
    stdRateMatrix qPos s s = -∑ t ∈ Finset.univ.erase s, qPos s t := by
  rw [stdRateMatrix_apply, qNeg_diag, negOutRate_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
  ring

/-- Every row of `stdRateMatrix qPos` sums to `0`. -/
theorem sum_stdRateMatrix_row (qPos : S → S → ℝ) (s : S) :
    ∑ t : S, stdRateMatrix qPos s t = 0 := by
  simp only [stdRateMatrix_apply, Finset.sum_add_distrib, sum_qNeg_row, negOutRate_def,
    add_neg_cancel]

@[simp, grind =] theorem stdRateMatrix_zero : stdRateMatrix (0 : S → S → ℝ) = 0 := by
  ext s t; by_cases hst : s = t
  · subst hst; simp
  · simp [hst]

/-- Additivity of `ProbabilityTheory.stdRateMatrix`. -/
theorem stdRateMatrix_add (q₁ q₂ : S → S → ℝ) :
    stdRateMatrix (fun s t ↦ q₁ s t + q₂ s t) = stdRateMatrix q₁ + stdRateMatrix q₂ := by
  ext s t; by_cases hst : s = t
  · subst hst; simp [Finset.sum_add_distrib]; ring
  · simp [hst]

/-- Scalar homogeneity of `ProbabilityTheory.stdRateMatrix`. -/
theorem stdRateMatrix_smul (c : ℝ) (qPos : S → S → ℝ) :
    stdRateMatrix (fun s t ↦ c * qPos s t) = c • stdRateMatrix qPos := by
  ext s t; by_cases hst : s = t
  · subst hst; simp [← Finset.mul_sum]; ring
  · simp [hst]

/-- `stdRateMatrix qPos` is a `Matrix.IsMarkovGenerator` iff `qPos` has nonnegative off-diagonal. -/
theorem isMarkovGenerator_stdRateMatrix_iff (qPos : S → S → ℝ) :
    (stdRateMatrix qPos).IsMarkovGenerator ↔ IsNonnegOffDiag qPos := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff, isNonnegOffDiag_iff]
  refine ⟨fun h s t hst ↦ ?_, fun h ↦ ⟨fun s t hst ↦ ?_, sum_stdRateMatrix_row qPos⟩⟩
  · simpa [stdRateMatrix_of_ne qPos hst] using h.1 s t hst
  · simpa [stdRateMatrix_of_ne qPos hst] using h s t hst

/-- Any entrywise nonnegative generalized rate kernel `qPos` induces a Markov generator. -/
theorem isMarkovGenerator_stdRateMatrix {qPos : S → S → ℝ} (hq : ∀ s t, 0 ≤ qPos s t) :
    (stdRateMatrix qPos).IsMarkovGenerator :=
  (isMarkovGenerator_stdRateMatrix_iff qPos).mpr fun s t _ ↦ hq s t

/-- Two generalized rate kernels determine the same `stdRateMatrix` iff they agree off-diagonal.
In particular, `stdRateMatrix qPos` is invariant under changing the self-transition diagonal. -/
theorem stdRateMatrix_eq_iff (qPos₁ qPos₂ : S → S → ℝ) :
    stdRateMatrix qPos₁ = stdRateMatrix qPos₂ ↔ ∀ s t, s ≠ t → qPos₁ s t = qPos₂ s t := by
  refine ⟨fun h s t hst ↦ by simpa [stdRateMatrix_of_ne _ hst] using congr_fun (congr_fun h s) t,
    fun h ↦ Matrix.ext fun s t ↦ ?_⟩
  by_cases hst : s = t
  · subst hst; rw [stdRateMatrix_diag, stdRateMatrix_diag]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun u hu ↦ h s u (Finset.ne_of_mem_erase hu).symm)
  · rw [stdRateMatrix_of_ne _ hst, stdRateMatrix_of_ne _ hst, h s t hst]

/-- The departure rate of `stdRateMatrix qPos` coincides with `ProbabilityTheory.outgoingRate`. -/
theorem departureRate_stdRateMatrix (qPos : S → S → ℝ) (s : S) :
    Matrix.departureRate (stdRateMatrix qPos) s = outgoingRate qPos s := by
  rw [Matrix.departureRate_eq_neg_diag_of_row_sum (sum_stdRateMatrix_row qPos s),
    stdRateMatrix_diag, neg_neg, outgoingRate_def]

/-- `outgoingRate (stdRateMatrix qPos)` agrees with `outgoingRate qPos`. -/
theorem outgoingRate_stdRateMatrix (qPos : S → S → ℝ) (s : S) :
    outgoingRate (stdRateMatrix qPos) s = outgoingRate qPos s := by
  rw [← Matrix.departureRate_eq_outgoingRate, departureRate_stdRateMatrix]

/-- `stdRateMatrix qPos` coincides with `ProbabilityTheory.jumpRateMatrix qPos`. -/
theorem stdRateMatrix_eq_jumpRateMatrix (qPos : S → S → ℝ) :
    stdRateMatrix qPos = jumpRateMatrix qPos := by
  ext s t; by_cases hst : s = t
  · subst hst; rw [stdRateMatrix_diag, jumpRateMatrix_diag]
  · rw [stdRateMatrix_of_ne _ hst, jumpRateMatrix_of_ne _ hst]

/-- For a Markov generator `Q` and nonnegative diagonal `d`, `posRateKernel Q d` is nonnegative. -/
theorem posRateKernel_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {d : S → ℝ}
    (hd : ∀ s, 0 ≤ d s) (s t : S) : 0 ≤ posRateKernel Q d s t := by
  by_cases hst : s = t
  · subst hst; simpa using hd s
  · simpa [hst] using hQ.offDiag hst

/-- For any matrix `Q` with zero row sums and any diagonal `d`, `stdRateMatrix` recovers `Q`. -/
theorem stdRateMatrix_posRateKernel_of_row_sum {Q : Matrix S S ℝ} (hrow : ∀ s, ∑ t, Q s t = 0)
    (d : S → ℝ) : stdRateMatrix (posRateKernel Q d) = Q := by
  ext s t; by_cases hst : s = t
  · subst hst; rw [stdRateMatrix_diag]
    have hsum : ∑ u ∈ Finset.univ.erase s, posRateKernel Q d s u =
        ∑ u ∈ Finset.univ.erase s, Q s u :=
      Finset.sum_congr rfl fun u hu ↦ posRateKernel_of_ne Q d (Finset.ne_of_mem_erase hu).symm
    rw [hsum, ← Matrix.departureRate_def, Matrix.departureRate_eq_neg_diag_of_row_sum (hrow s),
      neg_neg]
  · rw [stdRateMatrix_of_ne _ hst, posRateKernel_of_ne Q d hst]

/-- Every Markov generator `Q` is recovered as `stdRateMatrix (posRateKernel Q d)`. -/
theorem stdRateMatrix_posRateKernel {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (d : S → ℝ) :
    stdRateMatrix (posRateKernel Q d) = Q :=
  stdRateMatrix_posRateKernel_of_row_sum hQ.row_sum d

/-- Converse construction: every Markov generator `Q` arises as `stdRateMatrix qPos` for an
entrywise nonnegative generalized rate kernel `qPos` with any prescribed nonnegative diagonal `d`.
-/
theorem exists_posRateKernel_stdRateMatrix {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {d : S → ℝ} (hd : ∀ s, 0 ≤ d s) :
    ∃ qPos : S → S → ℝ, (∀ s t, 0 ≤ qPos s t) ∧ (∀ s, qPos s s = d s) ∧ stdRateMatrix qPos = Q :=
  ⟨posRateKernel Q d, posRateKernel_nonneg hQ hd, posRateKernel_diag Q d,
    stdRateMatrix_posRateKernel hQ d⟩

end GeneralizedRateKernels

/-! ### 2. Kemeny--Snell strong lumpability and quotient aggregations -/

section StrongLumpability
variable {S SHat : Type*}

/-- Entrywise evaluation of `detKernel φ * MHat` as pullback along `φ`. -/
theorem detKernel_mul_apply [Fintype SHat] [DecidableEq SHat] (φ : S → SHat)
    (MHat : Matrix SHat SHat ℝ) (s : S) (y : SHat) :
    (detKernel (R := ℝ) φ * MHat) s y = MHat (φ s) y := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single (φ s) (fun z _ hzs ↦ by simp [detKernel_apply, hzs.symm]) (by simp)]
  simp [detKernel_apply]

/-- Kemeny--Snell **strong lumpability** of `M : Matrix S S ℝ` (stochastic matrix or Markov
generator) with respect to `φ : S → SHat`: states in the same fiber of `φ` have identical summed
transition weights (or rates) into every fiber of `φ`. -/
def IsStronglyLumpable [Fintype S] [DecidableEq SHat] (M : Matrix S S ℝ) (φ : S → SHat) : Prop :=
  ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
    ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₁ t =
      ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₂ t

theorem isStronglyLumpable_def [Fintype S] [DecidableEq SHat] (M : Matrix S S ℝ) (φ : S → SHat) :
    IsStronglyLumpable M φ ↔
      ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
        ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₁ t =
          ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₂ t := Iff.rfl

@[simp, grind =] theorem isStronglyLumpable_iff [Fintype S] [DecidableEq SHat]
    (M : Matrix S S ℝ) (φ : S → SHat) :
    IsStronglyLumpable M φ ↔
      ∀ s₁ s₂ : S, φ s₁ = φ s₂ → ∀ y : SHat,
        ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₁ t =
          ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s₂ t := Iff.rfl

section BasicLumpability
variable [Fintype S] [DecidableEq SHat]

/-- The zero matrix is strongly lumpable with respect to every aggregation map `φ`. -/
theorem isStronglyLumpable_zero (φ : S → SHat) : IsStronglyLumpable (0 : Matrix S S ℝ) φ :=
  fun _ _ _ _ ↦ by simp

/-- The identity matrix is strongly lumpable with respect to every aggregation map `φ`. -/
theorem isStronglyLumpable_one [DecidableEq S] (φ : S → SHat) :
    IsStronglyLumpable (1 : Matrix S S ℝ) φ := by
  intro s₁ s₂ hφ y
  have hrow (s : S) : ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), (1 : Matrix S S ℝ) s t =
      if φ s = y then 1 else 0 := by
    rw [Finset.sum_filter,
      Finset.sum_eq_single s (fun t _ hts ↦ by simp [Matrix.one_apply_ne hts.symm]) (by simp)]
    simp
  rw [hrow s₁, hrow s₂, hφ]

/-- Sum of two strongly lumpable matrices is strongly lumpable. -/
theorem IsStronglyLumpable.add {M₁ M₂ : Matrix S S ℝ} {φ : S → SHat}
    (h₁ : IsStronglyLumpable M₁ φ) (h₂ : IsStronglyLumpable M₂ φ) :
    IsStronglyLumpable (M₁ + M₂) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.add_apply, Finset.sum_add_distrib, h₁ s₁ s₂ hφ y, h₂ s₁ s₂ hφ y]

/-- Negation preserves strong lumpability. -/
theorem IsStronglyLumpable.neg {M : Matrix S S ℝ} {φ : S → SHat} (hM : IsStronglyLumpable M φ) :
    IsStronglyLumpable (-M) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.neg_apply, Finset.sum_neg_distrib, hM s₁ s₂ hφ y]

/-- Difference of two strongly lumpable matrices is strongly lumpable. -/
theorem IsStronglyLumpable.sub {M₁ M₂ : Matrix S S ℝ} {φ : S → SHat}
    (h₁ : IsStronglyLumpable M₁ φ) (h₂ : IsStronglyLumpable M₂ φ) :
    IsStronglyLumpable (M₁ - M₂) φ := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Scalar multiples preserve strong lumpability. -/
theorem IsStronglyLumpable.smul {M : Matrix S S ℝ} {φ : S → SHat} (hM : IsStronglyLumpable M φ)
    (c : ℝ) : IsStronglyLumpable (c • M) φ := fun s₁ s₂ hφ y ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM s₁ s₂ hφ y]

/-- Product of two strongly lumpable matrices is strongly lumpable. -/
theorem IsStronglyLumpable.mul {M₁ M₂ : Matrix S S ℝ} {φ : S → SHat}
    (h₁ : IsStronglyLumpable M₁ φ) (h₂ : IsStronglyLumpable M₂ φ) :
    IsStronglyLumpable (M₁ * M₂) φ := by
  intro s₁ s₂ hφ y
  have hsum (s : S) : ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), (M₁ * M₂) s t =
      ∑ z ∈ Finset.univ.image φ, ∑ u ∈ Finset.univ.filter (fun u ↦ φ u = z),
        M₁ s u * ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M₂ u t := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ.image φ)
      (fun u _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ u))]
  rw [hsum s₁, hsum s₂]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.mp hz
  have hconst (s : S) : ∑ u ∈ Finset.univ.filter (fun u ↦ φ u = z),
      M₁ s u * ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M₂ u t =
      (∑ u ∈ Finset.univ.filter (fun u ↦ φ u = z), M₁ s u) *
        ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M₂ u₀ t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [h₂ u u₀ ((Finset.mem_filter.mp hu).2.trans hu₀.symm) y]
  rw [hconst s₁, hconst s₂, h₁ s₁ s₂ hφ z]

/-- Natural-number powers preserve strong lumpability. -/
theorem IsStronglyLumpable.pow [DecidableEq S] {M : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable M φ) (n : ℕ) : IsStronglyLumpable (M ^ n) φ := by
  induction n with
  | zero => rw [pow_zero]; exact isStronglyLumpable_one φ
  | succ n ih => rw [pow_succ]; exact ih.mul hL

/-- For any nonzero `Δ`, `1 + Δ • Q` is strongly lumpable iff `Q` is. -/
theorem isStronglyLumpable_one_add_smul_iff [DecidableEq S] (Q : Matrix S S ℝ) (φ : S → SHat)
    {Δ : ℝ} (hΔ : Δ ≠ 0) : IsStronglyLumpable (1 + Δ • Q) φ ↔ IsStronglyLumpable Q φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isStronglyLumpable_one φ).add (h.smul Δ)⟩
  have hQ : Q = Δ⁻¹ • ((1 + Δ • Q) - 1) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  rw [hQ]; exact (h.sub (isStronglyLumpable_one φ)).smul Δ⁻¹

/-- For any nonzero `Λ`, `Matrix.uniformizedChain Q Λ` is strongly lumpable iff `Q` is. -/
theorem isStronglyLumpable_uniformizedChain_iff [DecidableEq S] (Q : Matrix S S ℝ) (φ : S → SHat)
    {Λ : ℝ} (hΛ : Λ ≠ 0) :
    IsStronglyLumpable (Matrix.uniformizedChain Q Λ) φ ↔ IsStronglyLumpable Q φ := by
  rw [Matrix.uniformizedChain_def]
  exact isStronglyLumpable_one_add_smul_iff Q φ (inv_ne_zero hΛ)

/-- Any matrix whose rows are constant on fibers of `φ` is strongly lumpable for `φ`. -/
theorem isStronglyLumpable_of_row_eq {M : Matrix S S ℝ} {φ : S → SHat}
    (hrow : ∀ s₁ s₂, φ s₁ = φ s₂ → ∀ t, M s₁ t = M s₂ t) : IsStronglyLumpable M φ :=
  fun s₁ s₂ hφ _ ↦ Finset.sum_congr rfl fun t _ ↦ hrow s₁ s₂ hφ t

/-- Quotient (lumped) matrix on `SHat` induced by `M : Matrix S S ℝ` and a surjection `φ : S → SHat`
via `hφ.hasRightInverse.choose`. Under `IsStronglyLumpable M φ`, it is independent of fiber
representatives (`lumpedMatrix_apply_eq`). -/
noncomputable def lumpedMatrix (M : Matrix S S ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) : Matrix SHat SHat ℝ :=
  fun x y ↦ ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t

theorem lumpedMatrix_def (M : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix M φ hφ =
      fun x y ↦ ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t :=
  rfl

theorem lumpedMatrix_apply (M : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ)
    (x y : SHat) :
    lumpedMatrix M φ hφ x y =
      ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M (hφ.hasRightInverse.choose x) t := rfl

/-- Representative independence of `lumpedMatrix` under `IsStronglyLumpable M φ`. -/
theorem lumpedMatrix_apply_eq {M : Matrix S S ℝ} {φ : S → SHat} (hL : IsStronglyLumpable M φ)
    (hφ : Function.Surjective φ) {s : S} {x : SHat} (hs : φ s = x) (y : SHat) :
    lumpedMatrix M φ hφ x y = ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s t :=
  hL (hφ.hasRightInverse.choose x) s ((hφ.hasRightInverse.choose_spec x).trans hs.symm) y

/-- Evaluation of `lumpedMatrix` at `φ s` under strong lumpability. -/
theorem lumpedMatrix_apply_map {M : Matrix S S ℝ} {φ : S → SHat} (hL : IsStronglyLumpable M φ)
    (hφ : Function.Surjective φ) (s : S) (y : SHat) :
    lumpedMatrix M φ hφ (φ s) y = ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s t :=
  lumpedMatrix_apply_eq hL hφ rfl y

@[simp, grind =] theorem lumpedMatrix_zero (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix (0 : Matrix S S ℝ) φ hφ = 0 := by ext x y; simp [lumpedMatrix_apply]

@[simp, grind =] theorem lumpedMatrix_one [DecidableEq S] (φ : S → SHat)
    (hφ : Function.Surjective φ) : lumpedMatrix (1 : Matrix S S ℝ) φ hφ = 1 := by
  ext x y; rw [lumpedMatrix_apply, Finset.sum_filter]
  set g := hφ.hasRightInverse.choose
  have hgx : φ (g x) = x := hφ.hasRightInverse.choose_spec x
  rw [Finset.sum_eq_single (g x) (fun t _ htg ↦ by simp [Matrix.one_apply_ne htg.symm]) (by simp)]
  simp [Matrix.one_apply, hgx]

/-- Additivity of `ProbabilityTheory.lumpedMatrix`. -/
theorem lumpedMatrix_add (M₁ M₂ : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix (M₁ + M₂) φ hφ = lumpedMatrix M₁ φ hφ + lumpedMatrix M₂ φ hφ := by
  ext x y; simp only [lumpedMatrix_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- Negation commutes with `ProbabilityTheory.lumpedMatrix`. -/
theorem lumpedMatrix_neg (M : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix (-M) φ hφ = -lumpedMatrix M φ hφ := by
  ext x y; simp only [lumpedMatrix_apply, Matrix.neg_apply, Finset.sum_neg_distrib]

/-- Subtraction commutes with `ProbabilityTheory.lumpedMatrix`. -/
theorem lumpedMatrix_sub (M₁ M₂ : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix (M₁ - M₂) φ hφ = lumpedMatrix M₁ φ hφ - lumpedMatrix M₂ φ hφ := by
  ext x y; simp only [lumpedMatrix_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- Scalar multiplication commutes with `ProbabilityTheory.lumpedMatrix`. -/
theorem lumpedMatrix_smul (c : ℝ) (M : Matrix S S ℝ) (φ : S → SHat) (hφ : Function.Surjective φ) :
    lumpedMatrix (c • M) φ hφ = c • lumpedMatrix M φ hφ := by
  ext x y; simp only [lumpedMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Affine Euler step compatibility: `lumpedMatrix (1 + Δ • Q) φ hφ = 1 + Δ • lumpedMatrix Q φ hφ`.
-/
theorem lumpedMatrix_one_add_smul [DecidableEq S] (Q : Matrix S S ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) (Δ : ℝ) :
    lumpedMatrix (1 + Δ • Q) φ hφ = 1 + Δ • lumpedMatrix Q φ hφ := by
  rw [lumpedMatrix_add, lumpedMatrix_one, lumpedMatrix_smul]

/-- Uniformization commutes with lumping. -/
theorem lumpedMatrix_uniformizedChain [DecidableEq S] (Q : Matrix S S ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) (Λ : ℝ) :
    lumpedMatrix (Matrix.uniformizedChain Q Λ) φ hφ =
      Matrix.uniformizedChain (lumpedMatrix Q φ hφ) Λ := by
  rw [Matrix.uniformizedChain_def, Matrix.uniformizedChain_def, lumpedMatrix_one_add_smul]

/-- Entrywise evaluation of `M * detKernel φ` as a fiber sum. -/
theorem mul_detKernel_apply (M : Matrix S S ℝ) (φ : S → SHat) (s : S) (y : SHat) :
    (M * detKernel (R := ℝ) φ) s y = ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s t := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [detKernel_apply]; split_ifs <;> simp

/-- Lumped generalized positive transition rate kernel on `SHat`. -/
noncomputable def lumpedPosRate (qPos : S → S → ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) (x y : SHat) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), qPos (hφ.hasRightInverse.choose x) t

theorem lumpedPosRate_def (qPos : S → S → ℝ) (φ : S → SHat) (hφ : Function.Surjective φ)
    (x y : SHat) :
    lumpedPosRate qPos φ hφ x y =
      ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), qPos (hφ.hasRightInverse.choose x) t := rfl

/-- `lumpedPosRate` is entrywise nonnegative whenever `qPos` is entrywise nonnegative. -/
theorem lumpedPosRate_nonneg {qPos : S → S → ℝ} (hq : ∀ s t, 0 ≤ qPos s t) (φ : S → SHat)
    (hφ : Function.Surjective φ) (x y : SHat) : 0 ≤ lumpedPosRate qPos φ hφ x y :=
  Finset.sum_nonneg fun t _ ↦ hq _ t

/-- Representative independence of `lumpedPosRate` whenever `qPos` is strongly lumpable for `φ`. -/
theorem lumpedPosRate_apply_eq {qPos : S → S → ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable qPos φ) (hφ : Function.Surjective φ) {s : S} {x : SHat}
    (hs : φ s = x) (y : SHat) :
    lumpedPosRate qPos φ hφ x y = ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), qPos s t :=
  lumpedMatrix_apply_eq hL hφ hs y

/-- If `qPos` is strongly lumpable for `φ`, then so is `stdRateMatrix qPos`. -/
theorem isStronglyLumpable_stdRateMatrix_of_isStronglyLumpable [DecidableEq S]
    {qPos : S → S → ℝ} {φ : S → SHat} (hL : IsStronglyLumpable qPos φ) :
    IsStronglyLumpable (stdRateMatrix qPos) φ := by
  intro s₁ s₂ hφ y
  have hneg : negOutRate qPos s₁ = negOutRate qPos s₂ := by
    rw [negOutRate_def, negOutRate_def]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ.image φ)
        (fun t _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ t)),
      ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ.image φ)
        (fun t _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ t))]
    exact Finset.sum_congr rfl fun z _ ↦ hL s₁ s₂ hφ z
  have hqNeg (s : S) : ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), qNeg qPos s t =
      if φ s = y then negOutRate qPos s else 0 := by
    rw [Finset.sum_filter,
      Finset.sum_eq_single s (fun t _ hts ↦ by simp [qNeg_of_ne qPos hts.symm]) (by simp),
      qNeg_diag]
  simp only [stdRateMatrix_apply, Finset.sum_add_distrib, hqNeg, hL s₁ s₂ hφ y, hφ, hneg]

/-- Generalized-rate sufficiency for strong lumpability: if `qPos s₁ t = qPos s₂ t` whenever
`φ s₁ = φ s₂`, then `stdRateMatrix qPos` is strongly lumpable with respect to `φ`. -/
theorem isStronglyLumpable_stdRateMatrix [DecidableEq S] {qPos : S → S → ℝ} {φ : S → SHat}
    (hrow : ∀ s₁ s₂, φ s₁ = φ s₂ → ∀ t, qPos s₁ t = qPos s₂ t) :
    IsStronglyLumpable (stdRateMatrix qPos) φ :=
  isStronglyLumpable_stdRateMatrix_of_isStronglyLumpable (isStronglyLumpable_of_row_eq hrow)

end BasicLumpability

section IntertwiningAndPreservation
variable [Fintype S] [Fintype SHat] [DecidableEq SHat]

/-- **Kemeny--Snell intertwining identity**:
`M * detKernel φ = detKernel φ * lumpedMatrix M φ hφ` for strongly lumpable `M`. -/
theorem mul_detKernel_eq_detKernel_mul_lumpedMatrix {M : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable M φ) (hφ : Function.Surjective φ) :
    M * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * lumpedMatrix M φ hφ := by
  ext s y; rw [mul_detKernel_apply, detKernel_mul_apply, lumpedMatrix_apply_map hL hφ]

/-- Uniqueness of the intertwined quotient matrix when `φ` is surjective. -/
theorem lumpedMatrix_eq_of_intertwine {M : Matrix S S ℝ} {MHat : Matrix SHat SHat ℝ}
    {φ : S → SHat} (hφ : Function.Surjective φ)
    (hI : M * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * MHat) :
    lumpedMatrix M φ hφ = MHat := by
  ext x y
  set s := hφ.hasRightInverse.choose x
  have h := congr_fun (congr_fun hI s) y
  rw [mul_detKernel_apply, detKernel_mul_apply, hφ.hasRightInverse.choose_spec x] at h
  exact h

/-- **Matrix intertwining characterization of strong lumpability**: `M` is strongly lumpable for `φ`
iff `∃ MHat, M * detKernel φ = detKernel φ * MHat`. -/
theorem isStronglyLumpable_iff_exists_intertwine (M : Matrix S S ℝ) (φ : S → SHat) :
    IsStronglyLumpable M φ ↔
      ∃ MHat : Matrix SHat SHat ℝ, M * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * MHat := by
  classical
  refine ⟨fun hL ↦ ?_, fun ⟨MHat, hI⟩ s₁ s₂ hφ y ↦ ?_⟩
  · let MHat : Matrix SHat SHat ℝ := fun x y ↦ if hx : ∃ s, φ s = x then
      ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M hx.choose t else 0
    refine ⟨MHat, Matrix.ext fun s y ↦ ?_⟩
    rw [mul_detKernel_apply, detKernel_mul_apply]
    have hx : ∃ u, φ u = φ s := ⟨s, rfl⟩
    change ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M s t =
      if hx : ∃ u, φ u = φ s then
        ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), M hx.choose t else 0
    rw [dite_eq_left hx]; exact hL s hx.choose hx.choose_spec.symm y
  · have h₁ := congr_fun (congr_fun hI s₁) y
    have h₂ := congr_fun (congr_fun hI s₂) y
    rw [mul_detKernel_apply, detKernel_mul_apply] at h₁ h₂; rw [h₁, h₂, hφ]

/-- Lumping commutes with matrix multiplication for strongly lumpable matrices. -/
theorem lumpedMatrix_mul {M₁ M₂ : Matrix S S ℝ} {φ : S → SHat}
    (h₁ : IsStronglyLumpable M₁ φ) (h₂ : IsStronglyLumpable M₂ φ) (hφ : Function.Surjective φ) :
    lumpedMatrix (M₁ * M₂) φ hφ = lumpedMatrix M₁ φ hφ * lumpedMatrix M₂ φ hφ := by
  apply lumpedMatrix_eq_of_intertwine hφ
  rw [Matrix.mul_assoc, mul_detKernel_eq_detKernel_mul_lumpedMatrix h₂ hφ, ← Matrix.mul_assoc,
    mul_detKernel_eq_detKernel_mul_lumpedMatrix h₁ hφ, Matrix.mul_assoc]

/-- Iterated intertwining: `M ^ n * detKernel φ = detKernel φ * (lumpedMatrix M φ hφ) ^ n`. -/
theorem pow_mul_detKernel [DecidableEq S] {M : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable M φ) (hφ : Function.Surjective φ) (n : ℕ) :
    M ^ n * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * lumpedMatrix M φ hφ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, mul_detKernel_eq_detKernel_mul_lumpedMatrix hL hφ,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- Lumping commutes with natural-number powers for strongly lumpable matrices. -/
theorem lumpedMatrix_pow [DecidableEq S] {M : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable M φ) (hφ : Function.Surjective φ) (n : ℕ) :
    lumpedMatrix (M ^ n) φ hφ = lumpedMatrix M φ hφ ^ n :=
  lumpedMatrix_eq_of_intertwine hφ (pow_mul_detKernel hL hφ n)

/-- The lumped matrix of any row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_lumpedMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (φ : S → SHat) (hφ : Function.Surjective φ) : IsStochasticMatrix (lumpedMatrix P φ hφ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ Finset.sum_nonneg fun t _ ↦ hP.nonneg _ t, fun x ↦ ?_⟩
  simp only [lumpedMatrix_apply]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact hP.row_sum _

/-- The lumped matrix of any Markov generator is a Markov generator. -/
theorem isMarkovGenerator_lumpedMatrix {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (φ : S → SHat) (hφ : Function.Surjective φ) : (lumpedMatrix Q φ hφ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ Finset.sum_nonneg fun t ht ↦ ?_, fun x ↦ ?_⟩
  · refine hQ.offDiag fun heq ↦ hxy ?_
    have hyt : φ t = y := (Finset.mem_filter.mp ht).2
    rwa [← heq, hφ.hasRightInverse.choose_spec x] at hyt
  · simp only [lumpedMatrix_apply]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact hQ.row_sum _

/-- **Continuous-time semigroup intertwining**: for any strongly lumpable matrix `Q` and `t : ℝ`,
`exp (t • Q) * detKernel φ = detKernel φ * exp (t • lumpedMatrix Q φ hφ)`. -/
theorem exp_smul_mul_detKernel [DecidableEq S] {Q : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable Q φ) (hφ : Function.Surjective φ) (t : ℝ) :
    NormedSpace.exp (t • Q) * detKernel (R := ℝ) φ =
      detKernel (R := ℝ) φ * NormedSpace.exp (t • lumpedMatrix Q φ hφ) := by
  set QHat := lumpedMatrix Q φ hφ
  set Φ := detKernel (R := ℝ) φ
  let mulR : Matrix S S ℝ →+ Matrix S SHat ℝ :=
    ⟨⟨fun A ↦ A * Φ, Matrix.zero_mul Φ⟩, fun A B ↦ Matrix.add_mul A B Φ⟩
  let mulL : Matrix SHat SHat ℝ →+ Matrix S SHat ℝ :=
    ⟨⟨fun B ↦ Φ * B, Matrix.mul_zero Φ⟩, fun A B ↦ Matrix.mul_add Φ A B⟩
  have hcontR : Continuous mulR := continuous_pi fun s ↦ continuous_pi fun y ↦
    continuous_finsetSum _ fun u _ ↦ (continuous_apply_apply s u).mul continuous_const
  have hcontL : Continuous mulL := continuous_pi fun s ↦ continuous_pi fun y ↦
    continuous_finsetSum _ fun z _ ↦ continuous_const.mul (continuous_apply_apply z y)
  have hserQ : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • Q) ^ n)
      (NormedSpace.exp (t • Q)) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  have hserQHat : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • QHat) ^ n)
      (NormedSpace.exp (t • QHat)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • QHat)
  have hLHS : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ * t ^ n) • (Q ^ n * Φ)))
      (NormedSpace.exp (t • Q) * Φ) := by
    refine (hserQ.map mulR hcontR).congr_fun fun n ↦ ?_
    change _ = (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) * Φ
    rw [smul_pow, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have hRHS : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ * t ^ n) • (Q ^ n * Φ)))
      (Φ * NormedSpace.exp (t • QHat)) := by
    refine (hserQHat.map mulL hcontL).congr_fun fun n ↦ ?_
    change _ = Φ * (((n.factorial : ℝ)⁻¹) • (t • QHat) ^ n)
    rw [smul_pow, Matrix.mul_smul, Matrix.mul_smul, smul_smul, pow_mul_detKernel hL hφ n]
  exact hLHS.unique hRHS

/-- Lumping commutes with the continuous-time matrix exponential semigroup. -/
theorem lumpedMatrix_exp_smul [DecidableEq S] {Q : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable Q φ) (hφ : Function.Surjective φ) (t : ℝ) :
    lumpedMatrix (NormedSpace.exp (t • Q)) φ hφ = NormedSpace.exp (t • lumpedMatrix Q φ hφ) :=
  lumpedMatrix_eq_of_intertwine hφ (exp_smul_mul_detKernel hL hφ t)

/-- Standard rate matrix formation commutes with lumping:
`lumpedMatrix (stdRateMatrix qPos) φ hφ = stdRateMatrix (lumpedPosRate qPos φ hφ)`. -/
theorem lumpedMatrix_stdRateMatrix [DecidableEq S] (qPos : S → S → ℝ) (φ : S → SHat)
    (hφ : Function.Surjective φ) :
    lumpedMatrix (stdRateMatrix qPos) φ hφ = stdRateMatrix (lumpedPosRate qPos φ hφ) := by
  ext x y
  set g := hφ.hasRightInverse.choose
  have hgx : φ (g x) = x := hφ.hasRightInverse.choose_spec x
  have hqNeg : ∑ t ∈ Finset.univ.filter (fun t ↦ φ t = y), qNeg qPos (g x) t =
      if x = y then negOutRate qPos (g x) else 0 := by
    rw [Finset.sum_filter,
      Finset.sum_eq_single (g x) (fun t _ htg ↦ by simp [qNeg_of_ne qPos htg.symm]) (by simp),
      qNeg_diag, hgx]
  have hneg : negOutRate (lumpedPosRate qPos φ hφ) x = negOutRate qPos (g x) := by
    rw [negOutRate_def, negOutRate_def]; congr 1
    simp only [lumpedPosRate_def]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [lumpedMatrix_apply, stdRateMatrix_apply, lumpedPosRate_def, qNeg_def, hneg]
  simp only [stdRateMatrix_apply, Finset.sum_add_distrib]
  exact congrArg (_ + ·) hqNeg

end IntertwiningAndPreservation

/-- Continuous-time matrix exponentials preserve strong lumpability under any surjection `φ`. -/
theorem isStronglyLumpable_exp_smul [Fintype S] [DecidableEq S] [DecidableEq SHat]
    {Q : Matrix S S ℝ} {φ : S → SHat} (hL : IsStronglyLumpable Q φ)
    (hφ : Function.Surjective φ) (t : ℝ) : IsStronglyLumpable (NormedSpace.exp (t • Q)) φ := by
  let _ : Finite SHat := Finite.of_surjective φ hφ
  let _ : Fintype SHat := Fintype.ofFinite SHat
  exact (isStronglyLumpable_iff_exists_intertwine _ φ).mpr
    ⟨NormedSpace.exp (t • lumpedMatrix Q φ hφ), exp_smul_mul_detKernel hL hφ t⟩

section LumpedDistributions
variable [Fintype S] [DecidableEq SHat]

/-- Pushforward (lumped) distribution `∑_{s : φ s = y} π s` along `φ : S → SHat`. -/
def lumpedDist (π : S → ℝ) (φ : S → SHat) (y : SHat) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ φ s = y), π s

theorem lumpedDist_def (π : S → ℝ) (φ : S → SHat) :
    lumpedDist π φ = fun y ↦ ∑ s ∈ Finset.univ.filter (fun s ↦ φ s = y), π s := rfl

@[simp, grind =] theorem lumpedDist_apply (π : S → ℝ) (φ : S → SHat) (y : SHat) :
    lumpedDist π φ y = ∑ s ∈ Finset.univ.filter (fun s ↦ φ s = y), π s := rfl

/-- `lumpedDist` preserves entrywise nonnegativity. -/
theorem lumpedDist_nonneg {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s) (φ : S → SHat) (y : SHat) :
    0 ≤ lumpedDist π φ y := Finset.sum_nonneg fun s _ ↦ hπ s

/-- Matrix-vector form of pushforward distributions: `lumpedDist π φ = π ᵥ* detKernel φ`. -/
theorem lumpedDist_eq_vecMul_detKernel (π : S → ℝ) (φ : S → SHat) :
    lumpedDist π φ = π ᵥ* detKernel (R := ℝ) φ := by
  ext y; rw [lumpedDist_apply, Matrix.vecMul, dotProduct, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [detKernel_apply]; split_ifs <;> simp

variable [Fintype SHat]

/-- Total mass is preserved under `lumpedDist`. -/
theorem sum_lumpedDist (π : S → ℝ) (φ : S → SHat) :
    ∑ y : SHat, lumpedDist π φ y = ∑ s : S, π s := by
  simp only [lumpedDist_apply]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ ↦ Finset.mem_univ _)]

/-- Pushforward of a probability weight vector is a probability weight vector. -/
theorem isProbWeight_lumpedDist {π : S → ℝ} (hπ : IsProbWeight π) (φ : S → SHat) :
    IsProbWeight (lumpedDist π φ) := ⟨lumpedDist_nonneg hπ.1 φ, by rw [sum_lumpedDist, hπ.2]⟩

/-- Pushforward action intertwining:
`lumpedDist π φ ᵥ* lumpedMatrix M φ hφ = lumpedDist (π ᵥ* M) φ`. -/
theorem vecMul_lumpedMatrix {M : Matrix S S ℝ} {φ : S → SHat} (hL : IsStronglyLumpable M φ)
    (hφ : Function.Surjective φ) (π : S → ℝ) :
    lumpedDist π φ ᵥ* lumpedMatrix M φ hφ = lumpedDist (π ᵥ* M) φ := by
  rw [lumpedDist_eq_vecMul_detKernel, lumpedDist_eq_vecMul_detKernel, Matrix.vecMul_vecMul,
    ← mul_detKernel_eq_detKernel_mul_lumpedMatrix hL hφ, ← Matrix.vecMul_vecMul]

/-- Pushforward of a stationary measure under a strongly lumpable matrix is stationary. -/
theorem isStationaryMeasure_lumpedDist {P : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable P φ) (hφ : Function.Surjective φ) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) :
    IsStationaryMeasure (lumpedMatrix P φ hφ) (lumpedDist π φ) := by
  rw [isStationaryMeasure_iff, vecMul_lumpedMatrix hL hφ, hπ]

/-- Pushforward of a DTMC stationary probability distribution under a strongly lumpable matrix. -/
theorem isDTMCStationary_lumpedDist {P : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable P φ) (hφ : Function.Surjective φ) {π : S → ℝ}
    (hπ : IsDTMCStationary P π) : IsDTMCStationary (lumpedMatrix P φ hφ) (lumpedDist π φ) := by
  refine ⟨isProbWeight_lumpedDist hπ.1 φ, fun y ↦ ?_⟩
  exact congr_fun (isStationaryMeasure_lumpedDist hL hφ (funext hπ.2)) y

/-- Pushforward of a left-annihilated measure (`π ᵥ* Q = 0`) is left-annihilated by the lumped
generator. -/
theorem vecMul_lumpedMatrix_eq_zero {Q : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable Q φ) (hφ : Function.Surjective φ) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) : lumpedDist π φ ᵥ* lumpedMatrix Q φ hφ = 0 := by
  rw [vecMul_lumpedMatrix hL hφ, hπ, lumpedDist_eq_vecMul_detKernel, Matrix.zero_vecMul]

/-- For a matrix `Q` with zero row sums, `IsCTMCGlobalBalance Q π` holds iff
`IsProbWeight π ∧ π ᵥ* Q = 0`. -/
theorem isCTMCGlobalBalance_iff_vecMul_eq_zero [DecidableEq S] {Q : Matrix S S ℝ}
    (hrow : ∀ s, ∑ t, Q s t = 0) (π : S → ℝ) :
    IsCTMCGlobalBalance Q π ↔ IsProbWeight π ∧ π ᵥ* Q = 0 := by
  let q : S → S → ℝ := Q
  change IsCTMCGlobalBalance q π ↔ IsProbWeight π ∧ π ᵥ* Q = 0
  rw [isCTMCGlobalBalance_iff]; refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]; refine forall_congr' fun t ↦ ?_
  have hout : outgoingRate q t = -Q t t := by
    rw [← Matrix.departureRate_eq_outgoingRate Q t,
      Matrix.departureRate_eq_neg_diag_of_row_sum (hrow t)]
  rw [hout, Matrix.vecMul, dotProduct, Pi.zero_apply,
    ← Finset.add_sum_erase Finset.univ (fun s ↦ π s * Q s t) (Finset.mem_univ t)]
  constructor <;> intro h <;> linarith

/-- Pushforward of a CTMC globally balanced probability distribution under a strongly lumpable
Markov generator is globally balanced for the lumped generator. -/
theorem isCTMCGlobalBalance_lumpedDist [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {φ : S → SHat} (hL : IsStronglyLumpable Q φ)
    (hφ : Function.Surjective φ) {π : S → ℝ} (hbal : IsCTMCGlobalBalance Q π) :
    IsCTMCGlobalBalance (lumpedMatrix Q φ hφ) (lumpedDist π φ) := by
  have hQHat := isMarkovGenerator_lumpedMatrix hQ φ hφ
  rw [isCTMCGlobalBalance_iff_vecMul_eq_zero hQ.row_sum] at hbal
  rw [isCTMCGlobalBalance_iff_vecMul_eq_zero hQHat.row_sum]
  exact ⟨isProbWeight_lumpedDist hbal.1 φ, vecMul_lumpedMatrix_eq_zero hL hφ hbal.2⟩

/-- Continuous-time distribution evolution commutes with lumping under strong lumpability. -/
theorem vecMul_exp_smul_lumpedMatrix [DecidableEq S] {Q : Matrix S S ℝ} {φ : S → SHat}
    (hL : IsStronglyLumpable Q φ) (hφ : Function.Surjective φ) (π : S → ℝ) (t : ℝ) :
    lumpedDist π φ ᵥ* NormedSpace.exp (t • lumpedMatrix Q φ hφ) =
      lumpedDist (π ᵥ* NormedSpace.exp (t • Q)) φ := by
  rw [lumpedDist_eq_vecMul_detKernel, lumpedDist_eq_vecMul_detKernel, Matrix.vecMul_vecMul,
    ← exp_smul_mul_detKernel hL hφ t, ← Matrix.vecMul_vecMul]

/-- **Lumped average cost invariance**: if `c s = cHat (φ s)` for all `s`, then
`∑ s, π s * c s = ∑ y, lumpedDist π φ y * cHat y`. -/
theorem sum_mul_eq_sum_lumpedDist_mul (π : S → ℝ) (φ : S → SHat) {c : S → ℝ} {cHat : SHat → ℝ}
    (hc : ∀ s, c s = cHat (φ s)) :
    ∑ s : S, π s * c s = ∑ y : SHat, lumpedDist π φ y * cHat y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lumpedDist_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [hc s, (Finset.mem_filter.mp hs).2]

/-- `ProbabilityTheory.stationaryAverageCost` is invariant under lumping when the cost factors
through `φ`. -/
theorem stationaryAverageCost_lumpedDist (π : S → ℝ) (φ : S → SHat) {c : S → ℝ} {cHat : SHat → ℝ}
    (hc : ∀ s, c s = cHat (φ s)) :
    stationaryAverageCost π c = stationaryAverageCost (lumpedDist π φ) cHat :=
  sum_mul_eq_sum_lumpedDist_mul π φ hc

end LumpedDistributions
end StrongLumpability

/-! ### 3. Independent product of Markov generators (Kronecker sum) -/

section ProductGenerators

section LiftAndProductBasic
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, DecidableEq (S i)]

/-- Coordinate lift of `M : Matrix (S i) (S i) ℝ` to `∀ j, S j`, fixing all coordinates `j ≠ i`. -/
def liftGenerator (i : ι) (M : Matrix (S i) (S i) ℝ) : Matrix (∀ j, S j) (∀ j, S j) ℝ :=
  fun s s' ↦ if ∀ j, j ≠ i → s j = s' j then M (s i) (s' i) else 0

theorem liftGenerator_def (i : ι) (M : Matrix (S i) (S i) ℝ) :
    liftGenerator i M = fun s s' ↦ if ∀ j, j ≠ i → s j = s' j then M (s i) (s' i) else 0 := rfl

theorem liftGenerator_apply (i : ι) (M : Matrix (S i) (S i) ℝ) (s s' : ∀ j, S j) :
    liftGenerator i M s s' = if ∀ j, j ≠ i → s j = s' j then M (s i) (s' i) else 0 := rfl

@[simp, grind =] theorem liftGenerator_apply_update (i : ι) (M : Matrix (S i) (S i) ℝ)
    (s : ∀ j, S j) (v : S i) : liftGenerator i M s (Function.update s i v) = M (s i) v := by
  rw [liftGenerator_apply, ite_eq_left fun j hj ↦ (Function.update_of_ne hj v s).symm,
    Function.update_self]

@[simp, grind =] theorem liftGenerator_apply_diag (i : ι) (M : Matrix (S i) (S i) ℝ)
    (s : ∀ j, S j) : liftGenerator i M s s = M (s i) (s i) := by
  rw [liftGenerator_apply, ite_eq_left fun _ _ ↦ rfl]

/-- `liftGenerator i M s s'` vanishes whenever `s` and `s'` differ at some coordinate `j ≠ i`. -/
theorem liftGenerator_apply_of_ne (i : ι) (M : Matrix (S i) (S i) ℝ) {s s' : ∀ j, S j} {j : ι}
    (hji : j ≠ i) (hneq : s j ≠ s' j) : liftGenerator i M s s' = 0 := by
  rw [liftGenerator_apply, ite_eq_right fun h ↦ hneq (h j hji)]

@[simp, grind =] theorem liftGenerator_zero (i : ι) :
    liftGenerator i (0 : Matrix (S i) (S i) ℝ) = 0 := by ext s s'; simp [liftGenerator_apply]

@[simp, grind =] theorem liftGenerator_one (i : ι) :
    liftGenerator i (1 : Matrix (S i) (S i) ℝ) = 1 := by
  ext s s'
  rw [liftGenerator_apply]
  by_cases hother : ∀ j, j ≠ i → s j = s' j
  · rw [ite_eq_left hother, Matrix.one_apply, Matrix.one_apply]
    have heq : (s i = s' i) ↔ (s = s') :=
      ⟨fun hi ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hi
        · exact hother j hj, fun h ↦ congr_fun h i⟩
    simp [heq]
  · rw [ite_eq_right hother, Matrix.one_apply_ne fun h ↦ hother fun j _ ↦ congr_fun h j]

/-- Additivity of `ProbabilityTheory.liftGenerator`. -/
theorem liftGenerator_add (i : ι) (A B : Matrix (S i) (S i) ℝ) :
    liftGenerator i (A + B) = liftGenerator i A + liftGenerator i B := by
  ext s s'
  change liftGenerator i (A + B) s s' = liftGenerator i A s s' + liftGenerator i B s s'
  simp only [liftGenerator_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Scalar homogeneity of `ProbabilityTheory.liftGenerator`. -/
theorem liftGenerator_smul (i : ι) (c : ℝ) (A : Matrix (S i) (S i) ℝ) :
    liftGenerator i (c • A) = c • liftGenerator i A := by
  ext s s'
  change liftGenerator i (c • A) s s' = c * liftGenerator i A s s'
  simp only [liftGenerator_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Independent product (Kronecker sum) generator `∑ i, liftGenerator i (Q i)` on `∀ j, S j`. -/
def productGenerator (Q : ∀ i, Matrix (S i) (S i) ℝ) : Matrix (∀ j, S j) (∀ j, S j) ℝ :=
  ∑ i : ι, liftGenerator i (Q i)

theorem productGenerator_def (Q : ∀ i, Matrix (S i) (S i) ℝ) :
    productGenerator Q = ∑ i : ι, liftGenerator i (Q i) := rfl

theorem productGenerator_apply (Q : ∀ i, Matrix (S i) (S i) ℝ) (s s' : ∀ j, S j) :
    productGenerator Q s s' = ∑ i : ι, liftGenerator i (Q i) s s' := by
  rw [productGenerator_def, Matrix.sum_apply]

@[simp, grind =] theorem productGenerator_apply_diag (Q : ∀ i, Matrix (S i) (S i) ℝ)
    (s : ∀ j, S j) : productGenerator Q s s = ∑ i : ι, Q i (s i) (s i) := by
  simp [productGenerator_apply]

/-- Single-coordinate off-diagonal entry of `productGenerator Q`. -/
theorem productGenerator_apply_update_ne (Q : ∀ i, Matrix (S i) (S i) ℝ) (s : ∀ j, S j) (i : ι)
    {v : S i} (hv : v ≠ s i) : productGenerator Q s (Function.update s i v) = Q i (s i) v := by
  rw [productGenerator_apply, Finset.sum_eq_single i]
  · exact liftGenerator_apply_update i (Q i) s v
  · intro k _ hki; exact liftGenerator_apply_of_ne k (Q k) hki.symm (by simpa using hv.symm)
  · simp

/-- `productGenerator Q s s'` vanishes whenever `s` and `s'` differ in at least two coordinates. -/
theorem productGenerator_apply_of_two_ne (Q : ∀ i, Matrix (S i) (S i) ℝ) {s s' : ∀ j, S j}
    {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) (h1 : s i₁ ≠ s' i₁) (h2 : s i₂ ≠ s' i₂) :
    productGenerator Q s s' = 0 := by
  rw [productGenerator_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = i₁
  · subst hk; exact liftGenerator_apply_of_ne k (Q k) h12.symm h2
  · exact liftGenerator_apply_of_ne k (Q k) (Ne.symm hk) h1

end LiftAndProductBasic

section LiftAndProductFinite
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Summing `liftGenerator i M s s' * f s'` over `s'` collapses to a sum over coordinate `i`. -/
theorem sum_liftGenerator_mul (i : ι) (M : Matrix (S i) (S i) ℝ) (s : ∀ j, S j)
    (f : (∀ j, S j) → ℝ) :
    ∑ s' : ∀ j, S j, liftGenerator i M s s' * f s' =
      ∑ v : S i, M (s i) v * f (Function.update s i v) := by
  have hsub : ∑ s' : ∀ j, S j, liftGenerator i M s s' * f s' =
      ∑ s' ∈ Finset.univ.image (Function.update s i), liftGenerator i M s s' * f s' := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun s' _ hs' ↦ ?_
    have hnot : ¬ ∀ j, j ≠ i → s j = s' j := fun h ↦ hs' <| Finset.mem_image.mpr
      ⟨s' i, Finset.mem_univ _, funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact Function.update_self j (s' j) s
        · rw [Function.update_of_ne hj]; exact h j hj⟩
    simp [liftGenerator_apply, hnot]
  rw [hsub, Finset.sum_image (fun v₁ _ v₂ _ h ↦ by simpa using congr_fun h i)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [liftGenerator_apply_update]

/-- Summing `f s * liftGenerator i M s s'` over `s` collapses to a sum over coordinate `i`. -/
theorem sum_mul_liftGenerator (i : ι) (M : Matrix (S i) (S i) ℝ) (s' : ∀ j, S j)
    (f : (∀ j, S j) → ℝ) :
    ∑ s : ∀ j, S j, f s * liftGenerator i M s s' =
      ∑ u : S i, f (Function.update s' i u) * M u (s' i) := by
  have hsub : ∑ s : ∀ j, S j, f s * liftGenerator i M s s' =
      ∑ s ∈ Finset.univ.image (Function.update s' i), f s * liftGenerator i M s s' := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    have hnot : ¬ ∀ j, j ≠ i → s j = s' j := fun h ↦ hs <| Finset.mem_image.mpr
      ⟨s i, Finset.mem_univ _, funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact Function.update_self j (s j) s'
        · rw [Function.update_of_ne hj]; exact (h j hj).symm⟩
    simp [liftGenerator_apply, hnot]
  rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h ↦ by simpa using congr_fun h i)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [liftGenerator_apply, ite_eq_left fun j hj ↦ Function.update_of_ne hj u s',
    Function.update_self]

/-- Multiplicativity of `liftGenerator` on the same coordinate. -/
theorem liftGenerator_mul_same (i : ι) (A B : Matrix (S i) (S i) ℝ) :
    liftGenerator i A * liftGenerator i B = liftGenerator i (A * B) := by
  ext s s'; rw [Matrix.mul_apply, sum_liftGenerator_mul, liftGenerator_apply]
  by_cases hother : ∀ j, j ≠ i → s j = s' j
  · rw [ite_eq_left hother, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [liftGenerator_apply,
      ite_eq_left fun j hj ↦ by rw [Function.update_of_ne hj]; exact hother j hj,
      Function.update_self]
  · rw [ite_eq_right hother]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnot : ¬ ∀ j, j ≠ i → Function.update s i v j = s' j := fun h ↦
      hother fun j hj ↦ by simpa [Function.update_of_ne hj] using h j hj
    simp [liftGenerator_apply, hnot]

/-- Natural-number powers commute with `liftGenerator`. -/
theorem liftGenerator_pow (i : ι) (A : Matrix (S i) (S i) ℝ) (n : ℕ) :
    liftGenerator i A ^ n = liftGenerator i (A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, liftGenerator_mul_same, ← pow_succ]

/-- Lifted operators on distinct coordinates commute (`i ≠ j`). -/
theorem liftGenerator_mul_liftGenerator_comm {i j : ι} (hij : i ≠ j)
    (A : Matrix (S i) (S i) ℝ) (B : Matrix (S j) (S j) ℝ) :
    liftGenerator i A * liftGenerator j B = liftGenerator j B * liftGenerator i A := by
  have heval {a b : ι} (hab : a ≠ b) (X : Matrix (S a) (S a) ℝ) (Y : Matrix (S b) (S b) ℝ)
      (s s' : ∀ k, S k) :
      (liftGenerator a X * liftGenerator b Y) s s' =
        if ∀ k, k ≠ a → k ≠ b → s k = s' k then X (s a) (s' a) * Y (s b) (s' b) else 0 := by
    rw [Matrix.mul_apply, sum_liftGenerator_mul]
    by_cases hother : ∀ k, k ≠ a → k ≠ b → s k = s' k
    · rw [ite_eq_left hother, Finset.sum_eq_single (s' a)]
      · rw [liftGenerator_apply, ite_eq_left fun k hk ↦ ?_, Function.update_of_ne hab.symm]
        by_cases hka : k = a
        · subst hka; exact Function.update_self k (s' k) s
        · rw [Function.update_of_ne hka]; exact hother k hka hk
      · intro v _ hva
        have hnot : ¬ ∀ k, k ≠ b → Function.update s a v k = s' k := fun h ↦
          hva (by simpa using h a hab)
        simp [liftGenerator_apply, hnot]
      · simp
    · rw [ite_eq_right hother]; refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬ ∀ k, k ≠ b → Function.update s a v k = s' k := fun h ↦
        hother fun k hka hkb ↦ by simpa [Function.update_of_ne hka] using h k hkb
      simp [liftGenerator_apply, hnot]
  ext s s'; rw [heval hij A B s s', heval hij.symm B A s s']
  have hiff : (∀ k, k ≠ i → k ≠ j → s k = s' k) ↔ (∀ k, k ≠ j → k ≠ i → s k = s' k) :=
    ⟨fun h k hkj hki ↦ h k hki hkj, fun h k hki hkj ↦ h k hkj hki⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → s k = s' k
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Lifting a Markov generator yields a Markov generator on the product state space. -/
theorem isMarkovGenerator_liftGenerator (i : ι) {M : Matrix (S i) (S i) ℝ}
    (hM : M.IsMarkovGenerator) : (liftGenerator i M).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun s s' hne ↦ ?_, fun s ↦ ?_⟩
  · rw [liftGenerator_apply]; split_ifs with hother
    · exact hM.offDiag fun heq ↦ hne (funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact heq
        · exact hother j hj)
    · exact le_rfl
  · have hrow := sum_liftGenerator_mul i M s (fun _ ↦ (1 : ℝ))
    simpa [hM.row_sum (s i)] using hrow

/-- Matrix exponential commutes with `liftGenerator`. -/
theorem exp_liftGenerator (i : ι) (A : Matrix (S i) (S i) ℝ) :
    NormedSpace.exp (liftGenerator i A) = liftGenerator i (NormedSpace.exp A) := by
  let liftHom : Matrix (S i) (S i) ℝ →+ Matrix (∀ j, S j) (∀ j, S j) ℝ :=
    ⟨⟨liftGenerator i, liftGenerator_zero i⟩, liftGenerator_add i⟩
  have hcont : Continuous liftHom := continuous_pi fun s ↦ continuous_pi fun s' ↦ by
    change Continuous fun M : Matrix (S i) (S i) ℝ ↦ liftGenerator i M s s'
    simp only [liftGenerator_apply]; split_ifs
    · exact continuous_apply_apply (s i) (s' i)
    · exact continuous_const
  have hserA : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hserL : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • liftGenerator i A ^ n)
      (NormedSpace.exp (liftGenerator i A)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (liftGenerator i A)
  have hmap : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • liftGenerator i A ^ n)
      (liftGenerator i (NormedSpace.exp A)) := by
    refine (hserA.map liftHom hcont).congr_fun fun n ↦ ?_
    change _ = liftGenerator i (((n.factorial : ℝ)⁻¹) • A ^ n)
    rw [liftGenerator_smul, liftGenerator_pow]
  exact hserL.unique hmap

/-- The independent product of Markov generators is a Markov generator. -/
theorem isMarkovGenerator_productGenerator {Q : ∀ i, Matrix (S i) (S i) ℝ}
    (hQ : ∀ i, (Q i).IsMarkovGenerator) : (productGenerator Q).IsMarkovGenerator := by
  rw [productGenerator_def]
  have hsum (J : Finset ι) : (∑ i ∈ J, liftGenerator i (Q i)).IsMarkovGenerator := by
    induction J using Finset.induction with
    | empty => simp
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi]; exact (isMarkovGenerator_liftGenerator i (hQ i)).add ih
  exact hsum Finset.univ

private lemma exp_sum_liftGenerator (J : Finset ι) (A : ∀ i, Matrix (S i) (S i) ℝ)
    (s s' : ∀ j, S j) :
    NormedSpace.exp (∑ i ∈ J, liftGenerator i (A i)) s s' =
      if ∀ j, j ∉ J → s j = s' j then ∏ i ∈ J, NormedSpace.exp (A i) (s i) (s' i) else 0 := by
  induction J using Finset.induction generalizing s with
  | empty =>
    simp only [Finset.sum_empty, NormedSpace.exp_zero, Matrix.one_apply, Finset.notMem_empty,
      Finset.prod_empty]
    by_cases h : s = s'
    · rw [ite_eq_left h, ite_eq_left fun j _ ↦ congr_fun h j]
    · rw [ite_eq_right h, ite_eq_right fun hall ↦ h (funext fun j ↦ hall j not_false)]
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi]
    have hcomm : Commute (liftGenerator i (A i)) (∑ k ∈ J, liftGenerator k (A k)) :=
      Commute.sum_right _ _ _ fun k hk ↦
        liftGenerator_mul_liftGenerator_comm (fun hik ↦ hi (by rwa [hik])) (A i) (A k)
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_liftGenerator, Matrix.mul_apply,
      sum_liftGenerator_mul]
    simp_rw [ih]
    by_cases hother : ∀ j, j ∉ insert i J → s j = s' j
    · rw [ite_eq_left hother, Finset.prod_insert hi, Finset.sum_eq_single (s' i)]
      · have hcond : ∀ j, j ∉ J → Function.update s i (s' i) j = s' j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact Function.update_self j (s' j) s
          · rw [Function.update_of_ne hji]; exact hother j (by simp [Finset.mem_insert, hji, hj])
        rw [ite_eq_left hcond]; congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (fun heq ↦ hi (by rwa [← heq]))]
      · intro v _ hvi
        have hnot : ¬ ∀ j, j ∉ J → Function.update s i v j = s' j := fun h ↦
          hvi (by simpa using h i hi)
        rw [ite_eq_right hnot, mul_zero]
      · simp
    · rw [ite_eq_right hother]; refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬ ∀ j, j ∉ J → Function.update s i v j = s' j := fun h ↦
        hother fun j hj ↦ by
          simp only [Finset.mem_insert, not_or] at hj
          simpa [Function.update_of_ne hj.1] using h j hj.2
      rw [ite_eq_right hnot, mul_zero]

/-- **Product semigroup factorization**:
`exp (productGenerator Q) s s' = ∏ i, exp (Q i) (s i) (s' i)`. -/
theorem exp_productGenerator (Q : ∀ i, Matrix (S i) (S i) ℝ) (s s' : ∀ j, S j) :
    NormedSpace.exp (productGenerator Q) s s' = ∏ i : ι, NormedSpace.exp (Q i) (s i) (s' i) := by
  simpa [productGenerator_def] using exp_sum_liftGenerator Finset.univ Q s s'

/-- **Time-indexed product semigroup factorization**:
`exp (t • productGenerator Q) s s' = ∏ i, exp (t • Q i) (s i) (s' i)` for all `t : ℝ`. -/
theorem exp_smul_productGenerator (Q : ∀ i, Matrix (S i) (S i) ℝ) (t : ℝ) (s s' : ∀ j, S j) :
    NormedSpace.exp (t • productGenerator Q) s s' =
      ∏ i : ι, NormedSpace.exp (t • Q i) (s i) (s' i) := by
  have hsmul : t • productGenerator Q = productGenerator (fun i ↦ t • Q i) := by
    rw [productGenerator_def, productGenerator_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (liftGenerator_smul i t (Q i)).symm
  rw [hsmul, exp_productGenerator]

private lemma productGenerator_mul_detKernel_eval {Q : ∀ i, Matrix (S i) (S i) ℝ}
    (hrow : ∀ j v, ∑ u : S j, Q j v u = 0) (i : ι) :
    productGenerator Q * detKernel (R := ℝ) (fun s : ∀ j, S j ↦ s i) =
      detKernel (R := ℝ) (fun s : ∀ j, S j ↦ s i) * Q i := by
  ext s y; rw [mul_detKernel_apply, detKernel_mul_apply]; simp only [productGenerator_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_filter]
    have hmul : ∑ s' : ∀ j, S j, (if s' i = y then liftGenerator i (Q i) s s' else 0) =
        ∑ s' : ∀ j, S j, liftGenerator i (Q i) s s' * (if s' i = y then 1 else 0) :=
      Finset.sum_congr rfl fun s' _ ↦ by split_ifs <;> simp
    rw [hmul, sum_liftGenerator_mul]; simp
  · intro k _ hki; rw [Finset.sum_filter]
    have hmul : ∑ s' : ∀ j, S j, (if s' i = y then liftGenerator k (Q k) s s' else 0) =
        ∑ s' : ∀ j, S j, liftGenerator k (Q k) s s' * (if s' i = y then 1 else 0) :=
      Finset.sum_congr rfl fun s' _ ↦ by split_ifs <;> simp
    rw [hmul, sum_liftGenerator_mul]; simp_rw [Function.update_of_ne hki.symm]
    split_ifs
    · simpa using hrow k (s k)
    · simp
  · simp

/-- If every coordinate generator has zero row sums, `productGenerator Q` is strongly lumpable for
every coordinate projection `s ↦ s i`. -/
theorem isStronglyLumpable_productGenerator_eval {Q : ∀ i, Matrix (S i) (S i) ℝ}
    (hrow : ∀ j v, ∑ u : S j, Q j v u = 0) (i : ι) :
    IsStronglyLumpable (productGenerator Q) (fun s : ∀ j, S j ↦ s i) :=
  (isStronglyLumpable_iff_exists_intertwine _ _).mpr
    ⟨Q i, productGenerator_mul_detKernel_eval hrow i⟩

/-- Lumping `productGenerator Q` along a surjective coordinate projection `s ↦ s i` recovers `Q i`.
-/
theorem lumpedMatrix_productGenerator_eval {Q : ∀ i, Matrix (S i) (S i) ℝ}
    (hrow : ∀ j v, ∑ u : S j, Q j v u = 0) (i : ι)
    (hφ : Function.Surjective (fun s : ∀ j, S j ↦ s i)) :
    lumpedMatrix (productGenerator Q) (fun s : ∀ j, S j ↦ s i) hφ = Q i :=
  lumpedMatrix_eq_of_intertwine hφ (productGenerator_mul_detKernel_eval hrow i)

end LiftAndProductFinite

section ProductDistBasic
variable {ι : Type*} [Fintype ι] {S : ι → Type*}

/-- Product weight vector `productDist π s = ∏ i, π i (s i)` on `∀ i, S i`. -/
def productDist (π : ∀ i, S i → ℝ) (s : ∀ i, S i) : ℝ := ∏ i : ι, π i (s i)

theorem productDist_def (π : ∀ i, S i → ℝ) : productDist π = fun s ↦ ∏ i : ι, π i (s i) := rfl

@[simp, grind =] theorem productDist_apply (π : ∀ i, S i → ℝ) (s : ∀ i, S i) :
    productDist π s = ∏ i : ι, π i (s i) := rfl

/-- `productDist π` is nonnegative whenever every marginal `π i` is nonnegative. -/
theorem productDist_nonneg {π : ∀ i, S i → ℝ} (hπ : ∀ i v, 0 ≤ π i v) (s : ∀ i, S i) :
    0 ≤ productDist π s := Finset.prod_nonneg fun i _ ↦ hπ i (s i)

variable [DecidableEq ι] [∀ i, Fintype (S i)]

/-- Total mass of `productDist π` equals the product of the marginal total masses. -/
theorem sum_productDist (π : ∀ i, S i → ℝ) :
    ∑ s : ∀ i, S i, productDist π s = ∏ i : ι, ∑ v : S i, π i v := (Fintype.prod_sum π).symm

/-- Product of probability weights is a probability weight on the product state space. -/
theorem isProbWeight_productDist {π : ∀ i, S i → ℝ} (hπ : ∀ i, IsProbWeight (π i)) :
    IsProbWeight (productDist π) :=
  ⟨productDist_nonneg fun i ↦ (hπ i).1, by rw [sum_productDist]; exact Finset.prod_eq_one fun i _ ↦
    (hπ i).2⟩

variable [∀ i, DecidableEq (S i)]

/-- Marginalizing `productDist π` onto coordinate `i` recovers `π i` when every marginal sums
to `1`. -/
theorem sum_productDist_coord {π : ∀ i, S i → ℝ} (hπ : ∀ i, ∑ v : S i, π i v = 1) (i : ι)
    (v : S i) :
    ∑ s ∈ Finset.univ.filter (fun s : ∀ j, S j ↦ s i = v), productDist π s = π i v := by
  let e : (∀ j : {j // j ≠ i}, S j.val) → ∀ j, S j :=
    fun r j ↦ if hj : j = i then hj ▸ v else r ⟨j, hj⟩
  have he_inj : Function.Injective e := fun r₁ r₂ h ↦ funext fun ⟨j, hj⟩ ↦ by
    simpa [e, hj] using congr_fun h j
  have himg : Finset.univ.filter (fun s : ∀ j, S j ↦ s i = v) = Finset.univ.image e := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hsi ↦ ⟨fun j ↦ s j.val, funext fun j ↦ ?_⟩, fun ⟨r, hr⟩ ↦ by subst hr; simp [e]⟩
    by_cases hj : j = i
    · subst hj; simpa [e] using hsi.symm
    · simp [e, hj]
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
  have hterm (r : ∀ j : {j // j ≠ i}, S j.val) :
      productDist π (e r) = π i v * ∏ j : {j // j ≠ i}, π j.val (r j) := by
    rw [productDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun j ↦ by simp)
        (fun j ↦ π j (e r j))]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.property]
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
  rw [Finset.prod_eq_one (fun j _ ↦ hπ j.val), mul_one]

/-- Lumping `productDist π` along the `i`-th coordinate projection recovers `π i`. -/
theorem lumpedDist_productDist_eval {π : ∀ i, S i → ℝ} (hπ : ∀ i, ∑ v : S i, π i v = 1) (i : ι) :
    lumpedDist (productDist π) (fun s : ∀ j, S j ↦ s i) = π i :=
  funext fun v ↦ sum_productDist_coord hπ i v

/-- Left action of `liftGenerator i M` on `productDist π` acts only on factor `i`. -/
theorem productDist_vecMul_liftGenerator (π : ∀ i, S i → ℝ) (i : ι)
    (M : Matrix (S i) (S i) ℝ) (s' : ∀ j, S j) :
    (productDist π ᵥ* liftGenerator i M) s' =
      (π i ᵥ* M) (s' i) * ∏ j ∈ Finset.univ.erase i, π j (s' j) := by
  rw [Matrix.vecMul, dotProduct, sum_mul_liftGenerator]
  have hprod (u : S i) : productDist π (Function.update s' i u) =
      π i u * ∏ j ∈ Finset.univ.erase i, π j (s' j) := by
    rw [productDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg (π i u * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp_rw [hprod, mul_right_comm _ _ (M _ _), ← Finset.sum_mul]; rfl

/-- If each `π i ᵥ* Q i = 0`, then `productDist π ᵥ* productGenerator Q = 0`. -/
theorem productDist_vecMul_productGenerator_eq_zero {Q : ∀ i, Matrix (S i) (S i) ℝ}
    {π : ∀ i, S i → ℝ} (hπ : ∀ i, π i ᵥ* Q i = 0) :
    productDist π ᵥ* productGenerator Q = 0 := by
  ext s'; rw [productGenerator_def, Matrix.vecMul_sum, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [productDist_vecMul_liftGenerator, hπ i, Pi.zero_apply, zero_mul]

/-- Product of globally balanced distributions is globally balanced for `productGenerator Q`. -/
theorem isCTMCGlobalBalance_productDist {Q : ∀ i, Matrix (S i) (S i) ℝ}
    (hQ : ∀ i, (Q i).IsMarkovGenerator) {π : ∀ i, S i → ℝ}
    (hbal : ∀ i, IsCTMCGlobalBalance (Q i) (π i)) :
    IsCTMCGlobalBalance (productGenerator Q) (productDist π) := by
  have hQprod := isMarkovGenerator_productGenerator hQ
  rw [isCTMCGlobalBalance_iff_vecMul_eq_zero hQprod.row_sum]
  have hbal' : ∀ i, IsProbWeight (π i) ∧ π i ᵥ* Q i = 0 := fun i ↦
    (isCTMCGlobalBalance_iff_vecMul_eq_zero (hQ i).row_sum (π i)).mp (hbal i)
  exact ⟨isProbWeight_productDist fun i ↦ (hbal' i).1,
    productDist_vecMul_productGenerator_eq_zero fun i ↦ (hbal' i).2⟩

end ProductDistBasic
end ProductGenerators

/-! ### 4. Nontrivial positive and negative witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive witness for `stdRateMatrix`: the all-ones generalized rate kernel on `Fin 2` (with
self-transition rate `1` on the diagonal) induces `Matrix.flipGeneratorFinTwo`. -/
theorem stdRateMatrix_const_one_fin_two :
    stdRateMatrix (fun _ _ : Fin 2 ↦ (1 : ℝ)) = Matrix.flipGeneratorFinTwo := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [stdRateMatrix_apply, qNeg_def, negOutRate_def, Matrix.flipGeneratorFinTwo_apply,
      Fin.sum_univ_two]

private def projFinThreeToTwo (i : Fin 3) : Fin 2 := if i.val < 2 then 0 else 1

private lemma surjective_projFinThreeToTwo : Function.Surjective projFinThreeToTwo := by
  intro y; fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩

private def lumpablePosRateFinThree (s t : Fin 3) : ℝ :=
  if s = 0 ∧ t = 1 then 2
  else if (s = 0 ∨ s = 1) ∧ t = 2 then 1
  else if s = 2 ∧ (t = 0 ∨ t = 1) then 1
  else 0

private def nonLumpablePosRateFinThree (s t : Fin 3) : ℝ := if s = 0 ∧ t = 2 then 1 else 0

/-- Positive witness: there exist a Markov generator `Q` on `Fin 3` and a surjection
`φ : Fin 3 → Fin 2` such that `Q` is strongly lumpable for `φ` (with distinct rows inside the
fiber `φ⁻¹(0)`) and its lumped generator is nonzero. -/
theorem exists_isStronglyLumpable_markovGenerator_fin_three :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (φ : Fin 3 → Fin 2) (hφ : Function.Surjective φ),
      Q.IsMarkovGenerator ∧ IsStronglyLumpable Q φ ∧ lumpedMatrix Q φ hφ ≠ 0 := by
  have hL : IsStronglyLumpable (stdRateMatrix lumpablePosRateFinThree) projFinThreeToTwo := by
    intro s₁ s₂ hφ y
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases y <;>
      simp_all [projFinThreeToTwo, Fin.sum_univ_three, Finset.sum_filter,
        stdRateMatrix_apply, qNeg_def, negOutRate_def, lumpablePosRateFinThree]
  refine ⟨stdRateMatrix lumpablePosRateFinThree, projFinThreeToTwo, surjective_projFinThreeToTwo,
    isMarkovGenerator_stdRateMatrix fun s t ↦ by
      simp only [lumpablePosRateFinThree]; split_ifs <;> norm_num,
    hL, fun hzero ↦ ?_⟩
  have h01 := congr_fun (congr_fun hzero 0) 1
  rw [lumpedMatrix_apply_eq hL surjective_projFinThreeToTwo (s := (0 : Fin 3)) (by decide)] at h01
  norm_num [Fin.sum_univ_three, Finset.sum_filter, projFinThreeToTwo,
    stdRateMatrix_apply, qNeg_def, negOutRate_def, lumpablePosRateFinThree] at h01

/-- Negative witness: there exist a Markov generator `Q` on `Fin 3` and a surjection
`φ : Fin 3 → Fin 2` such that `Q` fails strong lumpability for `φ`. -/
theorem exists_not_isStronglyLumpable_markovGenerator_fin_three :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (φ : Fin 3 → Fin 2),
      Q.IsMarkovGenerator ∧ Function.Surjective φ ∧ ¬ IsStronglyLumpable Q φ := by
  refine ⟨stdRateMatrix nonLumpablePosRateFinThree, projFinThreeToTwo,
    isMarkovGenerator_stdRateMatrix fun s t ↦ by
      simp only [nonLumpablePosRateFinThree]; split_ifs <;> norm_num,
    surjective_projFinThreeToTwo, fun hL ↦ ?_⟩
  have h01 := hL 0 1 (by decide) 1
  norm_num [Fin.sum_univ_three, Finset.sum_filter, projFinThreeToTwo,
    stdRateMatrix_apply, qNeg_def, negOutRate_def, nonLumpablePosRateFinThree] at h01

end Witnesses

end ProbabilityTheory
