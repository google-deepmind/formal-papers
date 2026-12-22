module

public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.CycleFlux
public import PaperLib.Probability.MarkovProcess.JumpChain

/-!
# Continuous-Time Markov Chain Deviation Matrix, Poisson Equation, and Cumulative Bias

This module develops the stationary distribution, deviation matrix (group inverse of `-Q`),
Poisson equation, and finite-horizon and asymptotic cumulative reward bias integrals for
irreducible finite-state continuous-time Markov chains (CTMCs) on `Matrix S S ℝ`
(`Q.IsIrreducibleGenerator`) via strict Poisson uniformization at rate `maxDepartureRate Q + 1`.

1. **Uniformized irreducibility and primitivity**: for any finite nonempty state space `S`,
   `Q.IsIrreducibleGenerator` holds if and only if `Q` is a Markov generator and the strictly lazy
   uniformized chain `uniformizedChain Q (maxDepartureRate Q + 1)` is irreducible, in which case
   the uniformized chain has strictly positive diagonal entries, is primitive, and is unichain.
2. **Stationary distribution and deviation matrix**: `IsIrreducibleGenerator.ctmcStationary`,
   `IsIrreducibleGenerator.ctmcStationaryMatrix`, and `IsIrreducibleGenerator.ctmcDeviationMatrix`
   rescale the discrete-time unichain objects by `(maxDepartureRate Q + 1)⁻¹`, satisfying
   `π ᵥ* Q = 0`, uniqueness among stationary probability distributions, equality with
   `Q.stationaryWeight` from `CycleFlux`, `(-Q) * D = D * (-Q) = 1 - Π`, and
   `π ᵥ* D = 0`, `D *ᵥ 1 = 0`, `Π * D = D * Π = 0`.
3. **Continuous-time Poisson equation**: for any reward vector `r : S → ℝ`, the bias vector
   `h := D *ᵥ r` uniquely solves `Q *ᵥ h = (π ⬝ᵥ r) • 1 - r` subject to `π ⬝ᵥ h = 0`.
4. **Finite-horizon and asymptotic cumulative reward bias**: `NormedSpace.exp (t • Q)` converges
   as `t → ∞` to `Π`, the centered cumulative reward integral over `[0, t]` equals
   `((D * (1 - NormedSpace.exp (t • Q))) *ᵥ r) i`, and as `t → ∞` it converges to `(D *ᵥ r) i`.
5. **Two-state asymmetric generator benchmark**: irreducibility and exact closed forms for
   `twoStateGenerator α₀ α₁` (`0 < α₀`, `0 < α₁`), together with the reducible witness
   `0 : Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `Matrix.IsIrreducibleGenerator.isIrreducible_uniformizedChain`,
  `Matrix.isIrreducibleGenerator_iff_uniformizedChain`,
  `Matrix.isIrreducibleGenerator_zero_of_subsingleton`,
  `Matrix.IsIrreducibleGenerator.exists_offDiag_pos`,
  `Matrix.IsIrreducibleGenerator.departureRate_pos`,
  `Matrix.IsIrreducibleGenerator.isPrimitive_uniformizedChain`,
  `Matrix.IsIrreducibleGenerator.isUnichain_uniformizedChain`.
* `Matrix.IsIrreducibleGenerator.ctmcStationary`,
  `Matrix.IsIrreducibleGenerator.ctmcStationaryMatrix`,
  `Matrix.IsIrreducibleGenerator.ctmcDeviationMatrix`,
  `Matrix.IsIrreducibleGenerator.eq_ctmcStationary`,
  `Matrix.IsIrreducibleGenerator.ctmcStationary_eq_stationaryWeight`,
  `Matrix.IsIrreducibleGenerator.neg_mul_ctmcDeviationMatrix`,
  `Matrix.IsIrreducibleGenerator.ctmcDeviationMatrix_mul_neg`.
* `Matrix.IsIrreducibleGenerator.mulVec_ctmcDeviationMatrix_mulVec`,
  `Matrix.IsIrreducibleGenerator.dotProduct_ctmcStationary_ctmcDeviationMatrix_mulVec`,
  `Matrix.IsIrreducibleGenerator.eq_ctmcDeviationMatrix_mulVec_of_poisson`.
* `Matrix.IsIrreducibleGenerator.tendsto_exp_smul_ctmcStationaryMatrix`,
  `Matrix.IsIrreducibleGenerator.integral_exp_smul_mulVec_sub`,
  `Matrix.IsIrreducibleGenerator.integral_exp_smul_mulVec_sub_mul`,
  `Matrix.IsIrreducibleGenerator.tendsto_integral_exp_smul_mulVec_sub_mul`.
* `Matrix.isIrreducibleGenerator_twoStateGenerator`,
  `Matrix.ctmcStationary_twoStateGenerator`,
  `Matrix.ctmcDeviationMatrix_twoStateGenerator_mulVec`,
  `Matrix.ctmcDeviationMatrix_twoStateGenerator`,
  `Matrix.not_isIrreducibleGenerator_zero_fin_two`.

## Source correspondence

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley,
  1994, Section 8.2 and Section 11.5.
* J. Keilson, *Markov Chain Models: Rarity and Exponentiality*, Springer, 1979, Chapter 2.
* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003, Section II.4.

## References

* Isaac Grosof, Yige Hong, Mor Harchol-Balter, *Analysis of Markovian Arrivals and Service with
  Applications to Intermittent Overload*, arXiv:2405.04102 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Irreducibility and primitivity of the strictly lazy uniformized chain -/

section BasicIrreducible

variable {S : Type*} [Fintype S]

/-- On a singleton state space, the zero generator is an irreducible Markov generator. -/
theorem isIrreducibleGenerator_zero_of_subsingleton [Subsingleton S] :
    (0 : Matrix S S ℝ).IsIrreducibleGenerator :=
  ⟨isMarkovGenerator_zero, fun u v ↦ Subsingleton.elim u v ▸ Relation.ReflTransGen.refl⟩

/-- On a nontrivial state space, every state of an irreducible generator has at least one strictly
positive outgoing off-diagonal transition rate. -/
theorem IsIrreducibleGenerator.exists_offDiag_pos [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i : S) : ∃ j ≠ i, 0 < Q i j := by
  obtain ⟨k, hki⟩ := exists_ne i
  rcases Relation.ReflTransGen.cases_head (hQ.reachable i k) with rfl | ⟨j, hij, _⟩
  · exact (hki rfl).elim
  · exact ⟨j, hij.1.symm, hij.2⟩

/-- On a nontrivial state space, every state of an irreducible generator has strictly positive
total departure rate. -/
theorem IsIrreducibleGenerator.departureRate_pos [DecidableEq S] [Nontrivial S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i : S) : 0 < departureRate Q i := by
  obtain ⟨j, hji, hj⟩ := hQ.exists_offDiag_pos i
  rw [departureRate_def]
  exact Finset.sum_pos' (fun k hk ↦ hQ.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hk).symm)
    ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩

end BasicIrreducible

section UniformizedIrreducible

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

private lemma maxDepartureRate_add_one_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    0 < maxDepartureRate Q + 1 := by
  linarith [maxDepartureRate_nonneg hQ.isMetzler]

private lemma departureRate_le_maxDepartureRate_add_one (Q : Matrix S S ℝ) (i : S) :
    departureRate Q i ≤ maxDepartureRate Q + 1 :=
  (departureRate_le_maxDepartureRate Q i).trans (by linarith)

private lemma isStochasticMatrix_uniformizedChain_add_one {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    IsStochasticMatrix (uniformizedChain Q (maxDepartureRate Q + 1)) :=
  isStochasticMatrix_uniformizedChain hQ (maxDepartureRate_add_one_pos hQ)
    (departureRate_le_maxDepartureRate_add_one Q)

/-- At uniformization rate `maxDepartureRate Q + 1`, every diagonal entry of the uniformized chain
of a Markov generator `Q` is strictly positive. -/
theorem IsMarkovGenerator.uniformizedChain_diag_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (i : S) : 0 < uniformizedChain Q (maxDepartureRate Q + 1) i i := by
  have hΛ : 0 < maxDepartureRate Q + 1 := maxDepartureRate_add_one_pos hQ
  have hle : departureRate Q i ≤ maxDepartureRate Q := departureRate_le_maxDepartureRate Q i
  rw [uniformizedChain_diag, hQ.diag_eq_neg_departureRate i]
  have hdiv : (maxDepartureRate Q + 1)⁻¹ * departureRate Q i < 1 := by
    rw [inv_mul_lt_iff₀ hΛ]; linarith
  linarith

/-- Every diagonal entry of `uniformizedChain Q (maxDepartureRate Q + 1)` is strictly positive for
an irreducible Markov generator `Q`. -/
theorem IsIrreducibleGenerator.uniformizedChain_diag_pos {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i : S) :
    0 < uniformizedChain Q (maxDepartureRate Q + 1) i i :=
  hQ.isMarkovGenerator.uniformizedChain_diag_pos i

/-- For an irreducible Markov generator `Q`, the strictly lazy uniformized chain at rate
`maxDepartureRate Q + 1` is irreducible. -/
theorem IsIrreducibleGenerator.isIrreducible_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    (uniformizedChain Q (maxDepartureRate Q + 1)).IsIrreducible := by
  let Λ := maxDepartureRate Q + 1
  let P := uniformizedChain Q Λ
  have hΛ : 0 < Λ := maxDepartureRate_add_one_pos hQ.isMarkovGenerator
  have hStoch : IsStochasticMatrix P :=
    isStochasticMatrix_uniformizedChain_add_one hQ.isMarkovGenerator
  refine ⟨fun i j ↦ hStoch.nonneg i j, fun i j ↦ ?_⟩
  let : Quiver S := P.toQuiver
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨(@Quiver.Hom.toPath S P.toQuiver i i ⟨hQ.uniformizedChain_diag_pos i⟩), by simp⟩
  · have htrans : Relation.TransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) i j :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hQ.reachable i j)).resolve_left hij.symm
    clear hij
    induction htrans with
    | @single b h =>
      have hP : 0 < P i b := by
        change 0 < uniformizedChain Q Λ i b
        rw [uniformizedChain_of_ne Q Λ h.1]
        exact mul_pos (inv_pos.mpr hΛ) h.2
      exact ⟨(@Quiver.Hom.toPath S P.toQuiver i b ⟨hP⟩), by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, _⟩ := ih
      have hP : 0 < P b c := by
        change 0 < uniformizedChain Q Λ b c
        rw [uniformizedChain_of_ne Q Λ hbc.1]
        exact mul_pos (inv_pos.mpr hΛ) hbc.2
      exact ⟨p.cons ⟨hP⟩, by simp⟩

/-- A matrix `Q : Matrix S S ℝ` on a finite nonempty state space is an irreducible Markov generator
if and only if `Q` is a Markov generator and its strictly lazy uniformized chain at rate
`maxDepartureRate Q + 1` is irreducible. -/
theorem isIrreducibleGenerator_iff_uniformizedChain (Q : Matrix S S ℝ) :
    Q.IsIrreducibleGenerator ↔
      Q.IsMarkovGenerator ∧ (uniformizedChain Q (maxDepartureRate Q + 1)).IsIrreducible := by
  refine ⟨fun hQ ↦ ⟨hQ.isMarkovGenerator, hQ.isIrreducible_uniformizedChain⟩, fun ⟨hM, hI⟩ ↦ ?_⟩
  refine ⟨hM, fun i j ↦ ?_⟩
  let Λ := maxDepartureRate Q + 1
  have hΛ : 0 < Λ := maxDepartureRate_add_one_pos hM
  let P := uniformizedChain Q Λ
  let : Quiver S := P.toQuiver
  have hpath : ∀ {w : S} (_ : @Quiver.Path S P.toQuiver i w),
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i w := by
    intro w p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons b c _ e ih =>
      rcases eq_or_ne b c with rfl | hbc
      · exact ih
      · have hP : 0 < uniformizedChain Q Λ b c := e.down
        rw [uniformizedChain_of_ne Q Λ hbc] at hP
        exact ih.tail ⟨hbc, pos_of_mul_pos_right hP (inv_nonneg.mpr hΛ.le)⟩
  obtain ⟨p, _⟩ := hI.connected i j
  exact hpath p

omit [Nonempty S] in
private lemma pow_diag_pos_of_diag_pos {P : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ P i j)
    (hdiag : ∀ i, 0 < P i i) (x : S) : ∀ k : ℕ, 0 < (P ^ k) x x
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (pow_apply_nonneg hnn k x z) (hnn z x))
      ⟨x, Finset.mem_univ x, mul_pos (pow_diag_pos_of_diag_pos hnn hdiag x k) (hdiag x)⟩

/-- For an irreducible Markov generator `Q`, the strictly lazy uniformized chain at rate
`maxDepartureRate Q + 1` is primitive. -/
theorem IsIrreducibleGenerator.isPrimitive_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    (uniformizedChain Q (maxDepartureRate Q + 1)).IsPrimitive := by
  have hStoch := isStochasticMatrix_uniformizedChain_add_one hQ.isMarkovGenerator
  rw [isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨hQ.isIrreducible_uniformizedChain, (isAperiodic_iff _).mpr fun x ↦ ⟨0, fun k _ ↦ ?_⟩⟩
  exact pow_diag_pos_of_diag_pos hStoch.nonneg hQ.uniformizedChain_diag_pos x k

/-- For an irreducible Markov generator `Q`, the uniformized chain at rate
`maxDepartureRate Q + 1` is a unichain stochastic matrix. -/
theorem IsIrreducibleGenerator.isUnichain_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    (uniformizedChain Q (maxDepartureRate Q + 1)).IsUnichain :=
  hQ.isIrreducible_uniformizedChain.isUnichain
    (isStochasticMatrix_uniformizedChain_add_one hQ.isMarkovGenerator)

/-! ### 2. Stationary distribution and deviation matrix -/

/-- Unique stationary probability distribution of an irreducible Markov generator `Q`. -/
noncomputable def IsIrreducibleGenerator.ctmcStationary {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : S → ℝ :=
  hQ.isUnichain_uniformizedChain.stationary

/-- Definitional expansion of `IsIrreducibleGenerator.ctmcStationary`. -/
theorem IsIrreducibleGenerator.ctmcStationary_def {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationary = hQ.isUnichain_uniformizedChain.stationary := by
  rfl

/-- Rank-one ergodic projection matrix with every row equal to `hQ.ctmcStationary`. -/
noncomputable def IsIrreducibleGenerator.ctmcStationaryMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : Matrix S S ℝ :=
  hQ.isUnichain_uniformizedChain.stationaryMatrix

/-- Definitional expansion of `IsIrreducibleGenerator.ctmcStationaryMatrix`. -/
theorem IsIrreducibleGenerator.ctmcStationaryMatrix_def {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationaryMatrix = hQ.isUnichain_uniformizedChain.stationaryMatrix := by
  rfl

/-- Deviation matrix (group inverse of `-Q`) of an irreducible Markov generator `Q`, obtained by
rescaling the uniformized chain's deviation matrix by `(maxDepartureRate Q + 1)⁻¹`. -/
noncomputable def IsIrreducibleGenerator.ctmcDeviationMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : Matrix S S ℝ :=
  (maxDepartureRate Q + 1)⁻¹ • hQ.isUnichain_uniformizedChain.deviationMatrix

/-- Definitional expansion of `IsIrreducibleGenerator.ctmcDeviationMatrix`. -/
theorem IsIrreducibleGenerator.ctmcDeviationMatrix_def {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcDeviationMatrix =
      (maxDepartureRate Q + 1)⁻¹ • hQ.isUnichain_uniformizedChain.deviationMatrix := by
  rfl

/-- The stationary vector `hQ.ctmcStationary` is a probability distribution on `S`. -/
theorem IsIrreducibleGenerator.isProbDist_ctmcStationary {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) : IsProbDist hQ.ctmcStationary :=
  hQ.isUnichain_uniformizedChain.isProbDist_stationary

/-- Every state has strictly positive stationary probability under an irreducible CTMC. -/
theorem IsIrreducibleGenerator.ctmcStationary_pos {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i : S) : 0 < hQ.ctmcStationary i := by
  rw [ctmcStationary_def, hQ.isUnichain_uniformizedChain.stationary_pos_iff_mem_uniqueClosedClass,
    hQ.isIrreducible_uniformizedChain.uniqueClosedClass_eq_univ hQ.isUnichain_uniformizedChain]
  exact Set.mem_univ i

/-- Generator stationarity `π ᵥ* Q = 0` for `hQ.ctmcStationary`. -/
theorem IsIrreducibleGenerator.ctmcStationary_vecMul {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationary ᵥ* Q = 0 := by
  have hΛ : maxDepartureRate Q + 1 ≠ 0 := (maxDepartureRate_add_one_pos hQ.isMarkovGenerator).ne'
  exact (isStationaryMeasure_uniformizedChain_iff Q hΛ hQ.ctmcStationary).mp
    hQ.isUnichain_uniformizedChain.isStationaryMeasure_stationary

/-- Uniqueness of the stationary probability distribution of an irreducible generator `Q`. -/
theorem IsIrreducibleGenerator.eq_ctmcStationary {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {π : S → ℝ} (hprob : IsProbDist π) (hstat : π ᵥ* Q = 0) :
    π = hQ.ctmcStationary := by
  have hΛ : maxDepartureRate Q + 1 ≠ 0 := (maxDepartureRate_add_one_pos hQ.isMarkovGenerator).ne'
  exact hQ.isUnichain_uniformizedChain.eq_stationary hprob
    ((isStationaryMeasure_uniformizedChain_iff Q hΛ π).mpr hstat)

/-- Agreement between the uniformized stationary distribution `hQ.ctmcStationary` and the
matrix-tree stationary weight distribution `Q.stationaryWeight` from `CycleFlux`. -/
theorem IsIrreducibleGenerator.ctmcStationary_eq_stationaryWeight {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationary = Q.stationaryWeight :=
  (hQ.eq_ctmcStationary (isProbDist_iff.mpr
    ⟨fun i ↦ (stationaryWeight_pos hQ i).le, sum_stationaryWeight_eq_one hQ⟩)
    (stationaryWeight_vecMul_eq_zero hQ)).symm

/-- Entrywise evaluation of `hQ.ctmcStationaryMatrix`. -/
@[simp, grind =] theorem IsIrreducibleGenerator.ctmcStationaryMatrix_apply {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (i j : S) :
    hQ.ctmcStationaryMatrix i j = hQ.ctmcStationary j :=
  hQ.isUnichain_uniformizedChain.stationaryMatrix_apply i j

private lemma neg_eq_smul_one_sub_uniformizedChain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    -Q = (maxDepartureRate Q + 1) • (1 - uniformizedChain Q (maxDepartureRate Q + 1)) := by
  have hΛ : maxDepartureRate Q + 1 ≠ 0 := (maxDepartureRate_add_one_pos hQ).ne'
  have h := congr_arg Neg.neg (smul_uniformizedChain_sub_one Q hΛ)
  simpa [smul_sub, neg_sub] using h.symm

/-- Left group-inverse identity `(-Q) * D = 1 - Π` for the CTMC deviation matrix. -/
theorem IsIrreducibleGenerator.neg_mul_ctmcDeviationMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    (-Q) * hQ.ctmcDeviationMatrix = 1 - hQ.ctmcStationaryMatrix := by
  have hΛ : maxDepartureRate Q + 1 ≠ 0 := (maxDepartureRate_add_one_pos hQ.isMarkovGenerator).ne'
  rw [neg_eq_smul_one_sub_uniformizedChain hQ.isMarkovGenerator, ctmcDeviationMatrix_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hΛ, one_smul,
    hQ.isUnichain_uniformizedChain.one_sub_mul_deviationMatrix, ctmcStationaryMatrix_def]

/-- Right group-inverse identity `D * (-Q) = 1 - Π` for the CTMC deviation matrix. -/
theorem IsIrreducibleGenerator.ctmcDeviationMatrix_mul_neg {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcDeviationMatrix * (-Q) = 1 - hQ.ctmcStationaryMatrix := by
  have hΛ : maxDepartureRate Q + 1 ≠ 0 := (maxDepartureRate_add_one_pos hQ.isMarkovGenerator).ne'
  rw [neg_eq_smul_one_sub_uniformizedChain hQ.isMarkovGenerator, ctmcDeviationMatrix_def,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hΛ, one_smul,
    hQ.isUnichain_uniformizedChain.deviationMatrix_mul_one_sub, ctmcStationaryMatrix_def]

/-- Zero stationary left-product `π ᵥ* D = 0` for the CTMC deviation matrix. -/
theorem IsIrreducibleGenerator.ctmcStationary_vecMul_ctmcDeviationMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationary ᵥ* hQ.ctmcDeviationMatrix = 0 := by
  rw [ctmcStationary_def, ctmcDeviationMatrix_def, vecMul_smul,
    hQ.isUnichain_uniformizedChain.stationary_vecMul_deviationMatrix, smul_zero]

/-- Zero row-sum identity `D *ᵥ 1 = 0` for the CTMC deviation matrix. -/
theorem IsIrreducibleGenerator.ctmcDeviationMatrix_mulVec_one {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcDeviationMatrix *ᵥ (1 : S → ℝ) = 0 := by
  rw [ctmcDeviationMatrix_def, Matrix.smul_mulVec,
    hQ.isUnichain_uniformizedChain.deviationMatrix_mulVec_one, smul_zero]

/-- Left annihilation `Π * D = 0` of the CTMC deviation matrix by the stationary projection. -/
theorem IsIrreducibleGenerator.ctmcStationaryMatrix_mul_ctmcDeviationMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcStationaryMatrix * hQ.ctmcDeviationMatrix = 0 := by
  rw [ctmcStationaryMatrix_def, ctmcDeviationMatrix_def, Matrix.mul_smul,
    hQ.isUnichain_uniformizedChain.stationaryMatrix_mul_deviationMatrix, smul_zero]

/-- Right annihilation `D * Π = 0` of the stationary projection by the CTMC deviation matrix. -/
theorem IsIrreducibleGenerator.ctmcDeviationMatrix_mul_ctmcStationaryMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    hQ.ctmcDeviationMatrix * hQ.ctmcStationaryMatrix = 0 := by
  rw [ctmcStationaryMatrix_def, ctmcDeviationMatrix_def, Matrix.smul_mul,
    hQ.isUnichain_uniformizedChain.deviationMatrix_mul_stationaryMatrix, smul_zero]

/-- Invariance `Π * exp (t • Q) = Π` of the stationary projection under the Markov semigroup. -/
theorem IsIrreducibleGenerator.ctmcStationaryMatrix_mul_exp_smul {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (t : ℝ) :
    hQ.ctmcStationaryMatrix * NormedSpace.exp (t • Q) = hQ.ctmcStationaryMatrix := by
  ext i j
  have hrow := congr_fun (vecMul_exp_smul_eq_self_of_vecMul_eq_zero hQ.ctmcStationary_vecMul t) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hrow

/-! ### 3. Continuous-time Poisson equation and uniqueness -/

private lemma ctmcStationaryMatrix_mulVec {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator)
    (v : S → ℝ) :
    hQ.ctmcStationaryMatrix *ᵥ v = (hQ.ctmcStationary ⬝ᵥ v) • (1 : S → ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Continuous-time Poisson equation: for any reward vector `r : S → ℝ`, the bias vector
`hQ.ctmcDeviationMatrix *ᵥ r` satisfies `Q *ᵥ (D *ᵥ r) = (π ⬝ᵥ r) • 1 - r`. -/
theorem IsIrreducibleGenerator.mulVec_ctmcDeviationMatrix_mulVec {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (r : S → ℝ) :
    Q *ᵥ (hQ.ctmcDeviationMatrix *ᵥ r) = (hQ.ctmcStationary ⬝ᵥ r) • (1 : S → ℝ) - r := by
  have hneg : ((-Q) * hQ.ctmcDeviationMatrix) *ᵥ r = (1 - hQ.ctmcStationaryMatrix) *ᵥ r :=
    congr_arg (· *ᵥ r) hQ.neg_mul_ctmcDeviationMatrix
  rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ctmcStationaryMatrix_mulVec hQ r] at hneg
  ext i
  have hi := congr_fun hneg i
  simp only [Pi.neg_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- Zero-stationary-mean normalization `π ⬝ᵥ (D *ᵥ r) = 0` of the bias vector. -/
theorem IsIrreducibleGenerator.dotProduct_ctmcStationary_ctmcDeviationMatrix_mulVec
    {Q : Matrix S S ℝ} (hQ : Q.IsIrreducibleGenerator) (r : S → ℝ) :
    hQ.ctmcStationary ⬝ᵥ (hQ.ctmcDeviationMatrix *ᵥ r) = 0 := by
  rw [Matrix.dotProduct_mulVec, hQ.ctmcStationary_vecMul_ctmcDeviationMatrix, zero_dotProduct]

/-- Uniqueness of the zero-mean solution to the continuous-time Poisson equation
`Q *ᵥ h = (π ⬝ᵥ r) • 1 - r`. -/
theorem IsIrreducibleGenerator.eq_ctmcDeviationMatrix_mulVec_of_poisson {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) {h r : S → ℝ}
    (hpoiss : Q *ᵥ h = (hQ.ctmcStationary ⬝ᵥ r) • (1 : S → ℝ) - r)
    (hmean : hQ.ctmcStationary ⬝ᵥ h = 0) :
    h = hQ.ctmcDeviationMatrix *ᵥ r := by
  have h1 : (hQ.ctmcDeviationMatrix * (-Q)) *ᵥ h = h := by
    rw [hQ.ctmcDeviationMatrix_mul_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
      ctmcStationaryMatrix_mulVec hQ h, hmean, zero_smul, sub_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, hpoiss, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hQ.ctmcDeviationMatrix_mulVec_one, smul_zero, zero_sub, neg_neg] at h1
  exact h1.symm

/-! ### 4. Finite-horizon and asymptotic cumulative reward bias integral -/

/-- Entrywise convergence `exp (t • Q) → Π` as `t → ∞` for an irreducible Markov generator `Q`. -/
theorem IsIrreducibleGenerator.tendsto_exp_smul_ctmcStationaryMatrix {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q)) atTop (𝓝 hQ.ctmcStationaryMatrix) := by
  have htv : Tendsto (Q.ctmcMaxTvDist hQ.ctmcStationary) atTop (𝓝 0) :=
    tendsto_ctmcMaxTvDist_of_isPrimitive hQ.isMarkovGenerator
      (maxDepartureRate_add_one_pos hQ.isMarkovGenerator)
      (departureRate_le_maxDepartureRate_add_one Q)
      hQ.isPrimitive_uniformizedChain hQ.ctmcStationary_vecMul hQ.isProbDist_ctmcStationary
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [ctmcStationaryMatrix_apply]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.mp htv) (ε / 2) (half_pos hε)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ctmcMaxTvDist_nonneg Q hQ.ctmcStationary t)] at ht
  rw [Real.dist_eq]
  have hle_sup : tvDistVec (NormedSpace.exp (t • Q) i) hQ.ctmcStationary ≤
      Q.ctmcMaxTvDist hQ.ctmcStationary t := by
    rw [ctmcMaxTvDist_eq_sup']
    exact Finset.le_sup' (fun x : S ↦ tvDistVec (NormedSpace.exp (t • Q) x) hQ.ctmcStationary)
      (Finset.mem_univ i)
  have hcoord : |NormedSpace.exp (t • Q) i j - hQ.ctmcStationary j| ≤
      2 * tvDistVec (NormedSpace.exp (t • Q) i) hQ.ctmcStationary := by
    rw [tvDistVec_apply]
    have hsingle : |NormedSpace.exp (t • Q) i j - hQ.ctmcStationary j| ≤
        ∑ x : S, |NormedSpace.exp (t • Q) i x - hQ.ctmcStationary x| :=
      Finset.single_le_sum
        (f := fun x : S ↦ |NormedSpace.exp (t • Q) i x - hQ.ctmcStationary x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  linarith

/-- Matrix interval integral of `exp (u • Q) - Π` over `[0, t]` equals `D * (1 - exp (t • Q))`. -/
theorem IsIrreducibleGenerator.matrixIntervalIntegral_exp_smul_sub {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (t : ℝ) :
    matrixIntervalIntegral (fun u ↦ NormedSpace.exp (u • Q) - hQ.ctmcStationaryMatrix) 0 t =
      hQ.ctmcDeviationMatrix * (1 - NormedSpace.exp (t • Q)) := by
  have hftc : NormedSpace.exp (t • Q) - 1 =
      matrixIntervalIntegral (fun u ↦ Q * NormedSpace.exp (u • Q)) 0 t := by
    have h0 := exp_smul_sub_eq_matrixIntervalIntegral Q 0 t
    simp only [zero_smul, NormedSpace.exp_zero, exp_smul_mul_self] at h0
    exact h0
  have hint : ∀ k j : S,
      IntervalIntegrable (fun u ↦ (Q * NormedSpace.exp (u • Q)) k j) volume 0 t :=
    intervalIntegrable_matrix_mul_apply continuous_const (continuous_exp_smul Q) 0 t
  have hmul := (matrixIntervalIntegral_const_mul (-hQ.ctmcDeviationMatrix) hint).symm
  rw [← hftc] at hmul
  have hlhs : (-hQ.ctmcDeviationMatrix) * (NormedSpace.exp (t • Q) - 1) =
      hQ.ctmcDeviationMatrix * (1 - NormedSpace.exp (t • Q)) := by
    rw [Matrix.neg_mul, mul_sub, mul_one, neg_sub, mul_sub, mul_one]
  have hfun : (fun u : ℝ ↦ (-hQ.ctmcDeviationMatrix) * (Q * NormedSpace.exp (u • Q))) =
      fun u : ℝ ↦ NormedSpace.exp (u • Q) - hQ.ctmcStationaryMatrix := by
    funext u
    calc (-hQ.ctmcDeviationMatrix) * (Q * NormedSpace.exp (u • Q))
        = (hQ.ctmcDeviationMatrix * (-Q)) * NormedSpace.exp (u • Q) := by
            rw [Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_neg, neg_mul]
      _ = (1 - hQ.ctmcStationaryMatrix) * NormedSpace.exp (u • Q) := by
            rw [hQ.ctmcDeviationMatrix_mul_neg]
      _ = NormedSpace.exp (u • Q) - hQ.ctmcStationaryMatrix := by
            rw [sub_mul, one_mul, hQ.ctmcStationaryMatrix_mul_exp_smul]
  rw [hlhs, hfun] at hmul
  exact hmul.symm

/-- Finite-horizon centered cumulative reward integral formula:
`∫ u in 0..t, ((exp (u • Q) *ᵥ r) i - π ⬝ᵥ r) = ((D * (1 - exp (t • Q))) *ᵥ r) i`. -/
theorem IsIrreducibleGenerator.integral_exp_smul_mulVec_sub {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (r : S → ℝ) (i : S) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, ((NormedSpace.exp (u • Q) *ᵥ r) i - hQ.ctmcStationary ⬝ᵥ r)) =
      ((hQ.ctmcDeviationMatrix * (1 - NormedSpace.exp (t • Q))) *ᵥ r) i := by
  have hint (j : S) : IntervalIntegrable
      (fun u ↦ (NormedSpace.exp (u • Q) i j - hQ.ctmcStationaryMatrix i j) * r j) volume 0 t := by
    refine IntervalIntegrable.mul_const ?_ (r j)
    exact intervalIntegrable_apply_of_continuous
      ((continuous_exp_smul Q).sub continuous_const) 0 t i j
  have hcongr : (∫ u in (0 : ℝ)..t, ((NormedSpace.exp (u • Q) *ᵥ r) i - hQ.ctmcStationary ⬝ᵥ r)) =
      ∫ u in (0 : ℝ)..t,
        ∑ j : S, (NormedSpace.exp (u • Q) i j - hQ.ctmcStationaryMatrix i j) * r j := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [hcongr, intervalIntegral.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint j]
  simp only [intervalIntegral.integral_mul_const, ← hQ.matrixIntervalIntegral_exp_smul_sub t]
  simp [Matrix.mulVec, dotProduct, matrixIntervalIntegral_apply]

/-- Uncentered finite-horizon cumulative reward bias formula:
`(∫ u in 0..t, (exp (u • Q) *ᵥ r) i) - (π ⬝ᵥ r) * t = ((D * (1 - exp (t • Q))) *ᵥ r) i`. -/
theorem IsIrreducibleGenerator.integral_exp_smul_mulVec_sub_mul {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (r : S → ℝ) (i : S) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) *ᵥ r) i) - (hQ.ctmcStationary ⬝ᵥ r) * t =
      ((hQ.ctmcDeviationMatrix * (1 - NormedSpace.exp (t • Q))) *ᵥ r) i := by
  have hcont : Continuous (fun u : ℝ ↦ (NormedSpace.exp (u • Q) *ᵥ r) i) :=
    (continuous_apply i).comp ((continuous_exp_smul Q).matrix_mulVec continuous_const)
  have hsub := intervalIntegral.integral_sub (hcont.intervalIntegrable 0 t)
    (intervalIntegrable_const (μ := volume) (c := hQ.ctmcStationary ⬝ᵥ r))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hsub
  rw [← hsub, hQ.integral_exp_smul_mulVec_sub r i t]

/-- Asymptotic cumulative reward bias limit: as `t → ∞`,
`(∫ u in 0..t, (exp (u • Q) *ᵥ r) i) - (π ⬝ᵥ r) * t` converges to `(D *ᵥ r) i`. -/
theorem IsIrreducibleGenerator.tendsto_integral_exp_smul_mulVec_sub_mul {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducibleGenerator) (r : S → ℝ) (i : S) :
    Tendsto
      (fun t : ℝ ↦
        (∫ u in (0 : ℝ)..t, (NormedSpace.exp (u • Q) *ᵥ r) i) - (hQ.ctmcStationary ⬝ᵥ r) * t)
      atTop (𝓝 ((hQ.ctmcDeviationMatrix *ᵥ r) i)) := by
  simp_rw [hQ.integral_exp_smul_mulVec_sub_mul r i]
  have hcont : Continuous (fun M : Matrix S S ℝ ↦ ((hQ.ctmcDeviationMatrix * (1 - M)) *ᵥ r) i) :=
    (continuous_apply i).comp
      ((continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const)
  have hlim := (hcont.tendsto hQ.ctmcStationaryMatrix).comp hQ.tendsto_exp_smul_ctmcStationaryMatrix
  have hval : ((hQ.ctmcDeviationMatrix * (1 - hQ.ctmcStationaryMatrix)) *ᵥ r) i =
      (hQ.ctmcDeviationMatrix *ᵥ r) i := by
    rw [mul_sub, mul_one, hQ.ctmcDeviationMatrix_mul_ctmcStationaryMatrix, sub_zero]
  rwa [hval] at hlim

end UniformizedIrreducible

/-! ### 5. Two-state asymmetric generator closed forms and non-vacuity -/

section TwoState

/-- For strictly positive rates `0 < α₀` and `0 < α₁`, `twoStateGenerator α₀ α₁` is an
irreducible Markov generator on `Fin 2`. -/
theorem isIrreducibleGenerator_twoStateGenerator {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    (twoStateGenerator α₀ α₁).IsIrreducibleGenerator := by
  refine ⟨isMarkovGenerator_twoStateGenerator h₀.le h₁.le, fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨by decide, by simpa using h₀⟩
  · exact Relation.ReflTransGen.single ⟨by decide, by simpa using h₁⟩
  · exact Relation.ReflTransGen.refl

/-- Closed-form stationary distribution of `twoStateGenerator α₀ α₁` (`0 < α₀`, `0 < α₁`). -/
theorem ctmcStationary_twoStateGenerator {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcStationary =
      fun i : Fin 2 ↦ match i with
        | 0 => α₁ / (α₀ + α₁)
        | 1 => α₀ / (α₀ + α₁) := by
  symm
  have hsum_pos : 0 < α₀ + α₁ := add_pos h₀ h₁
  refine (isIrreducibleGenerator_twoStateGenerator h₀ h₁).eq_ctmcStationary ⟨fun i ↦ ?_, ?_⟩ ?_
  · fin_cases i <;> positivity
  · simp [Fin.sum_univ_two]
    field_simp [hsum_pos.ne']
    ring
  · ext j
    fin_cases j <;>
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        field_simp [hsum_pos.ne']
        ring

@[simp, grind =] theorem ctmcStationary_twoStateGenerator_zero {α₀ α₁ : ℝ}
    (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcStationary 0 = α₁ / (α₀ + α₁) := by
  rw [ctmcStationary_twoStateGenerator h₀ h₁]

@[simp, grind =] theorem ctmcStationary_twoStateGenerator_one {α₀ α₁ : ℝ}
    (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcStationary 1 = α₀ / (α₀ + α₁) := by
  rw [ctmcStationary_twoStateGenerator h₀ h₁]

/-- Closed-form bias vector `D *ᵥ r` for `twoStateGenerator α₀ α₁` (`0 < α₀`, `0 < α₁`). -/
theorem ctmcDeviationMatrix_twoStateGenerator_mulVec {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁)
    (r : Fin 2 → ℝ) :
    (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix *ᵥ r =
      fun i : Fin 2 ↦ match i with
        | 0 => α₀ * (r 0 - r 1) / (α₀ + α₁) ^ 2
        | 1 => α₁ * (r 1 - r 0) / (α₀ + α₁) ^ 2 := by
  symm
  have hsum_pos : 0 < α₀ + α₁ := add_pos h₀ h₁
  refine (isIrreducibleGenerator_twoStateGenerator h₀ h₁).eq_ctmcDeviationMatrix_mulVec_of_poisson
    ?_ ?_
  · ext i
    fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₀, h₁]
        field_simp [hsum_pos.ne']
        ring
  · simp [dotProduct, Fin.sum_univ_two, h₀, h₁]
    field_simp [hsum_pos.ne']
    ring

@[simp, grind =] theorem ctmcDeviationMatrix_twoStateGenerator_mulVec_zero {α₀ α₁ : ℝ}
    (h₀ : 0 < α₀) (h₁ : 0 < α₁) (r : Fin 2 → ℝ) :
    ((isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix *ᵥ r) 0 =
      α₀ * (r 0 - r 1) / (α₀ + α₁) ^ 2 := by
  rw [ctmcDeviationMatrix_twoStateGenerator_mulVec h₀ h₁ r]

@[simp, grind =] theorem ctmcDeviationMatrix_twoStateGenerator_mulVec_one {α₀ α₁ : ℝ}
    (h₀ : 0 < α₀) (h₁ : 0 < α₁) (r : Fin 2 → ℝ) :
    ((isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix *ᵥ r) 1 =
      α₁ * (r 1 - r 0) / (α₀ + α₁) ^ 2 := by
  rw [ctmcDeviationMatrix_twoStateGenerator_mulVec h₀ h₁ r]

/-- Closed-form deviation matrix of `twoStateGenerator α₀ α₁` (`0 < α₀`, `0 < α₁`). -/
theorem ctmcDeviationMatrix_twoStateGenerator {α₀ α₁ : ℝ} (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => α₀ / (α₀ + α₁) ^ 2
        | 0, 1 => -α₀ / (α₀ + α₁) ^ 2
        | 1, 0 => -α₁ / (α₀ + α₁) ^ 2
        | 1, 1 => α₁ / (α₀ + α₁) ^ 2 := by
  ext i j
  have hcol :
      (isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix i j =
        ((isIrreducibleGenerator_twoStateGenerator h₀ h₁).ctmcDeviationMatrix *ᵥ
          Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  rw [hcol]
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁]

/-- Negative witness: the zero generator on `Fin 2` is not an irreducible Markov generator. -/
theorem not_isIrreducibleGenerator_zero_fin_two :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducibleGenerator := by
  intro h
  obtain ⟨j, _, hj⟩ := h.exists_offDiag_pos 0
  simp at hj

end TwoState

end Matrix
